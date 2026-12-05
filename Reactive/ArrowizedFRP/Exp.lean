
import Mathlib.Data.List.Induction
import Mathlib.Tactic.ApplyAt
import Aesop


mutual
  inductive Exp : Type -> Type 1 where
  |value {ty}: ty -> Exp ty

  |app {ty1 ty2} : Exp (ty1 → ty2) -> Exp ty1 -> Exp ty2
  |runTask {ty1 ty2} : Exp ty1 -> SF ty1 (Sum ty1 ty2) -> Exp ty2
  inductive SF : Type -> Type -> Type 1 where
    |arr {ty1 ty2} : Exp (ty1 → ty2) -> SF ty1 ty2
    |app {ty1 ty2 ty3} : SF ty1 (ty2 → ty3)
       -> SF ty1 ty2-> SF ty1 ty3
    |iu {ty1 ty2} : Exp ty2 -> SF ty1 ((ty2 → ty2)) ->
     SF ty1 ty2
    --|comp {ty1 ty2 ty3 } : SF (ty2) (ty3) -> SF (ty1) (ty2) -> SF (ty1) (ty3)
end
/-def lastInput  (x : α) : List α -> α
  |[] => x
  |y::ys => lastInput y ys-/


mutual
  inductive Exp.evalsTo : Exp α -> α -> Type 2
    |evals_value : Exp.evalsTo (Exp.value x) x
    |evals_app : Exp.evalsTo f f1 -> Exp.evalsTo x x1 -> Exp.evalsTo (Exp.app f x) (f1 x1)
    |evals_runTask_inr {x y sf input} : Exp.evalsTo input x
      -> SF.evalsTo sf [x] (Sum.inr y) -> Exp.evalsTo (.runTask input sf) y
    |evals_runTask_inl {x y z input sf sf1} : Exp.evalsTo input x
      -> SF.evalsTo sf [x] (Sum.inl y) -> SF.transition sf x sf1
      -> Exp.evalsTo (.runTask (.value y) sf1) z -> Exp.evalsTo (.runTask input sf) z

  inductive SF.evalsTo : SF α β -> List α -> β -> Type 2
    |evals_arr {f f1 y xs} : Exp.evalsTo f f1 -> (x::xs).getLast (List.cons_ne_nil x xs) =
        y -> SF.evalsTo (.arr f) (x::xs) (f1 y)
    |evals_app {f f1 y y1 xs} : SF.evalsTo f xs f1 -> SF.evalsTo y xs y1
        -> SF.evalsTo (.app f y) xs (f1 y1)
    |evals_iu_nil {init update init1} :  Exp.evalsTo init init1
     -> SF.evalsTo (.iu init update) [] init1
    |evals_iu_cons {f z x init update xs} :  SF.evalsTo update (x::xs) f
     -> SF.evalsTo (.iu init update) (x::xs).dropLast z
     -> SF.evalsTo (.iu init update) (x::xs) (f z)

    inductive SF.transition : SF α β -> α -> SF α β -> Type 2
      |transition_arr : SF.transition (.arr f) x (.arr f)
      |transition_app {f x f1 y y1} : SF.transition f x f1 -> SF.transition y x y1
        -> SF.transition (.app f y) x (.app f1 y1)
      |transition_iu {x init update update1 init1} : SF.transition update x update1
       -> SF.evalsTo (.iu init update) [x] init1
       -> SF.transition (.iu init update) x (.iu (Exp.value init1) update1)
end

def Exp.evalsToMeasure {exp : Exp α} {val : α} : evalsTo exp val -> Nat
  |.evals_value => 1
  |.evals_runTask_inr h _ => evalsToMeasure h
  |.evals_runTask_inl h1 _ _ h2 => max (evalsToMeasure h1) ((evalsToMeasure h2) + 1)
  |@evalsTo.evals_app _ _ _ _ _ _ h1 h2 => max (evalsToMeasure h1) (evalsToMeasure h2)





theorem SF.transition_arr f x (sf : SF α β) : transition (arr f) x sf -> sf=arr f := by
  intro h
  cases h
  eq_refl

def SF.evalsTo_arr (f : Exp (α -> β)) x xs y  : evalsTo (arr f) (x::xs) y ->
  Exp.evalsTo (Exp.app f (Exp.value ((x::xs).getLast (List.cons_ne_nil x xs)))) y := by
    intro h
    cases h
    apply Exp.evalsTo.evals_app
    · assumption
    rename_i h1
    rw[h1]
    apply Exp.evalsTo.evals_value
-- It's a probem Exp.evalsTo_fn would need SF.evalsTo_fn and conversely
mutual
theorem Exp.evalsTo_fn (exp : Exp α) (x1 x2 : α) :
  exp.evalsTo x1 -> exp.evalsTo x2 -> x1=x2 := by
    intro h1 h2
    cases h1 with
    |evals_value => cases h2 ; eq_refl
    |evals_app =>
      cases h2
      apply congr
      · apply Exp.evalsTo_fn
        · assumption
        assumption
      apply Exp.evalsTo_fn
      · assumption
      assumption
    |evals_runTask_inr =>
      cases h2
      · rename Type => β
        rename_i input1 _ _ _ _ input2 _ _
        have h : input1 = input2 := by
          apply Exp.evalsTo_fn
          ·assumption
          assumption
        rename_i h1
        rw[<-h] at h1
        have h2 : @Sum.inr β α x1 = Sum.inr x2 := by
          apply SF.evalsTo_fn
          ·assumption
          assumption
        injection h2
      rename_i β x input h5 sf h4 x3 y1 sf1 h3 h2 h1 h
      have h6 : x3 = x := by
        apply Exp.evalsTo_fn
        ·assumption
        assumption
      rw[h6] at h2
      have h7 : @Sum.inr β α x1 = Sum.inl y1 := by
        apply SF.evalsTo_fn
        ·assumption
        assumption
      contradiction
    |evals_runTask_inl =>
      rename_i β x y input h5 sf sf1 h4 h3 h
      cases h2
      ·rename_i x3 _ _
       have h6 : x3 = x := by
        apply Exp.evalsTo_fn
        ·assumption
        assumption
       rename_i h7
       rw[h6] at h7
       have h8 : @Sum.inl β α y = Sum.inr x2 := by
          apply SF.evalsTo_fn
          ·assumption
          assumption
       contradiction
      rename_i x3 y1 sf2 h1 h2 h6 h7
      have h8 := Exp.evalsTo_fn input x3 x
      rw[h8] at h2
      rw[h8] at h6
      have h9 := SF.transition_fn sf x sf1 sf2
      rw[h9] at h
      have h10 := SF.evalsTo_fn sf [x] (Sum.inl y1) (Sum.inl y) h2 h4
      have h11 : y1=y := by injection h10
      rw[h11] at h7
      apply Exp.evalsTo_fn
      assumption
      assumption
      assumption
      assumption
      assumption
      assumption
      assumption
      assumption
      /-cases h
      cases h7
      rename_i x5 h15 h14 x4 h13 h12
      have h16 : x5 = x4 := by
        apply Exp.evalsTo_fn
        assumption
        assumption
      rw[h16] at h14
      have h17 : @Sum.inr β α x1 = Sum.inr x2 := by
        apply SF.evalsTo_fn
        assumption
        assumption
      injection h17
      rename_i x6 h17 h16 x4 x5 sf3 h15 h14 h13 h12
      have h18 : x6 = x4 := by
        apply Exp.evalsTo_fn
        assumption
        assumption
      rw[h18] at h16
      have h19 : Sum.inr x1 = Sum.inl x5 := by
        apply SF.evalsTo_fn
        assumption
        assumption
      contradiction-/


    termination_by p1 p2 => (sizeOf exp, 0,Exp.evalsToMeasure p1) decreasing_by
      ·grind only [= Exp.app.sizeOf_spec, = Prod.lex_def]
      ·grind only [= Exp.app.sizeOf_spec, = Prod.lex_def]
      ·grind only [= Exp.runTask.sizeOf_spec, = Prod.lex_def]
      ·grind only [= Exp.runTask.sizeOf_spec, = Prod.lex_def]
      ·grind only [= Exp.runTask.sizeOf_spec, = Prod.lex_def]
      ·grind only [= Exp.runTask.sizeOf_spec, = Prod.lex_def]
      ·grind only [= Exp.runTask.sizeOf_spec, = Prod.lex_def]
      grind only [= Exp.runTask.sizeOf_spec, = Prod.lex_def]
      grind only [= Exp.runTask.sizeOf_spec, = Prod.lex_def]
      grind only [= Exp.runTask.sizeOf_spec, = Prod.lex_def]
      aesop
      sorry














theorem SF.transition_fn (sf : SF α β) (x : α) (sf1 sf2 : SF α β) :
  sf.transition x sf1 -> sf.transition x sf2 -> sf1 = sf2 := sorry


theorem SF.evalsTo_fn (sf : SF α β) (xs : List α) (y1 y2 : β) :
  sf.evalsTo xs y1 -> sf.evalsTo xs y2 -> y1 = y2 := by
    intro h1 h2
    cases h1
    · rename_i h3 f f1 h1
      cases h2
      rename_i h2
      apply congr
      · apply Exp.evalsTo_fn
        ·assumption
        assumption
      rw[<-h2,<-h3]
    · cases h2
      apply congr
      · apply SF.evalsTo_fn
        · assumption
        assumption
      apply SF.evalsTo_fn
      · assumption
      assumption
    · cases h2
      apply Exp.evalsTo_fn
      ·assumption
      assumption
    cases h2
    rename_i x xs f1 z1 init update h4 h2 f z h3 h1
    apply congr
    · exact SF.evalsTo_fn update (x :: xs) f1 f h4 h3
    apply SF.evalsTo_fn
    · assumption
    assumption
termination_by p1 p2 => (sizeOf sf, xs.length,sizeOf p2) decreasing_by
  ·grind only [= SF.arr.sizeOf_spec, = Prod.lex_def]
  ·grind only [= SF.app.sizeOf_spec, = Prod.lex_def]
  ·grind only [= SF.app.sizeOf_spec, = Prod.lex_def]
  ·grind only [= SF.iu.sizeOf_spec, = Prod.lex_def]
  ·grind only [= SF.iu.sizeOf_spec, = Prod.lex_def]
  grind only [= List.length_cons, = Prod.lex_def, = List.length_dropLast, #c8c7]
end
set_option maxRecDepth 10000
def SF.evalsTo_transition (sf : SF α β) (x1 : α) (x2 : α) (xs : List α) (y : β) (sf1 : SF α β) :
  evalsTo sf (x1::x2::xs) y -> transition sf x1 sf1 -> evalsTo sf1 (x2::xs) y := by
    intro h1 h2
    cases sf with
    |arr =>
      apply transition_arr at h2
      rw[h2]
      cases h1 with
      |evals_arr =>
      rename_i h1
      apply evalsTo.evals_arr
      · assumption
      assumption
    |app =>
     cases h2
     cases h1
     rename_i ty2 y3 f3 y1 f1 h3 h4 y2 f2 h1 h2
     apply evalsTo.evals_app
     · apply evalsTo_transition f3 x1 x2 xs f2 f1
       · exact h1
       exact h3
     apply evalsTo_transition y3 x1 x2 xs y2 y1
     · exact h2
     exact h4
    |iu init update =>
      induction xs using List.reverseRec generalizing init update y with
        |nil =>
          cases h2
          cases h1
          apply evalsTo.evals_iu_cons
          · apply evalsTo_transition
            · assumption
            assumption
          · simp only [List.dropLast_singleton]
            apply evalsTo.evals_iu_nil
            rename_i h3 f z h2 h1
            rename_i h1
            · simp only [List.dropLast_cons_cons, List.dropLast_singleton] at h1
              cases h3
              cases h1
              rename_i f1 z1 _ _ f z _ _
              have h : f1 z1 = f z := by
                apply congr
                ·apply evalsTo_fn
                 · assumption
                 assumption
                apply evalsTo_fn
                · assumption
                assumption
              rw[h]
              apply Exp.evalsTo.evals_value
        |append_singleton xs x3 ih =>
            cases h2
            cases h1
            apply evalsTo.evals_iu_cons
            · apply evalsTo_transition
              · assumption
              assumption
            rw[<- List.cons_append, List.dropLast_concat]
            apply ih
            · rename_i h
              conv at h =>
                lhs;rw[<- List.cons_append]
                simp; rhs
                rw[<- List.cons_append, List.dropLast_concat]
              exact h
            apply transition.transition_iu
            · assumption
            assumption
