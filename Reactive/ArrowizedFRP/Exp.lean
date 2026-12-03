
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
  inductive Exp.evalsTo : Exp α -> α -> Prop
    |evals_value : Exp.evalsTo (Exp.value x) x
    |evals_app : Exp.evalsTo f f1 -> Exp.evalsTo x x1 -> Exp.evalsTo (Exp.app f x) (f1 x1)
    |evals_runTask_inr {x y sf input} : Exp.evalsTo input x
      -> SF.evalsTo sf [x] (Sum.inr y) -> Exp.evalsTo (.runTask input sf) y
    |evals_runTask_inl {x y z input sf sf1} : Exp.evalsTo input x
      -> SF.evalsTo sf [x] (Sum.inl y) -> SF.transition sf x sf1
      -> Exp.evalsTo (.runTask (.value y) sf1) z -> Exp.evalsTo (.runTask input sf) z

  inductive SF.evalsTo : SF α β -> List α -> β -> Prop
    |evals_arr {f f1 y xs} : Exp.evalsTo f f1 -> (x::xs).getLast (List.cons_ne_nil x xs) =
        y -> SF.evalsTo (.arr f) (x::xs) (f1 y)
    |evals_app {f f1 y y1 xs} : SF.evalsTo f xs f1 -> SF.evalsTo y xs y1
        -> SF.evalsTo (.app f y) xs (f1 y1)
    |evals_iu_nil {init update init1} :  Exp.evalsTo init init1
     -> SF.evalsTo (.iu init update) [] init1
    |evals_iu_cons {f z x init update xs} :  SF.evalsTo update (x::xs) f
     -> SF.evalsTo (.iu init update) (x::xs).dropLast z
     -> SF.evalsTo (.iu init update) (x::xs) (f z)

    inductive SF.transition : SF α β -> α -> SF α β -> Prop
      |transition_arr : SF.transition (.arr f) x (.arr f)
      |transition_app {f x f1 y y1} : SF.transition f x f1 -> SF.transition y x y1
        -> SF.transition (.app f y) x (.app f1 y1)
      |transition_iu {x init update update1 init1} : SF.transition update x update1
       -> SF.evalsTo (.iu init update) [x] init1
       -> SF.transition (.iu init update) x (.iu (Exp.value init1) update1)
end


theorem SF.transition_arr f x (sf : SF α β) : transition (arr f) x sf -> sf=arr f := by
  intro h
  cases h
  eq_refl

theorem SF.evalsTo_arr (f : Exp (α -> β)) x xs y  : evalsTo (arr f) (x::xs) y ->
  Exp.evalsTo (Exp.app f (Exp.value ((x::xs).getLast (List.cons_ne_nil x xs)))) y := by
    intro h
    cases h
    apply Exp.evalsTo.evals_app
    · assumption
    rename_i h1
    rw[h1]
    apply Exp.evalsTo.evals_value
-- It's a probem Exp.evalsTo_fn would need SF.evalsTo_fn and conversely
theorem Exp.evalsTo_fn (exp : Exp α) (x1 x2 : α) :
  exp.evalsTo x1 -> exp.evalsTo x2 -> x1=x2 := by
    intro h1 h2
    cases h1 with
    |evals_value => cases h2 ; eq_refl
    |evals_app =>
      cases h2
      apply congr
      · apply evalsTo_fn
        · assumption
        assumption
      apply evalsTo_fn
      · assumption
      assumption
    |evals_runTask_inr y =>
      cases h2
      · sorry
      sorry
    |evals_runTask_inl =>
      cases h2
      · sorry
      sorry









theorem SF.evalsTo_fn (sf : SF α β) (xs : List α) (y1 y2 : β) :
  sf.evalsTo xs y1 -> sf.evalsTo xs y2 -> y1 = y2 := by
    intro h1 h2
    cases h1
    · rename_i h3 f f1 h1
      cases h2
      rename_i h2
      apply congr
      · sorry
      sorry
    · cases h2
      apply congr
      · apply evalsTo_fn
        · assumption
        assumption
      apply evalsTo_fn
      · assumption
      assumption
    · cases h2
      sorry
    cases h2
    rename_i x xs f1 z1 init update h4 h2 f z h3 h1
    apply congr
    · exact evalsTo_fn update (x :: xs) f1 f h4 h3
    apply evalsTo_fn
    · assumption
    assumption
    termination_by sizeOf sf + xs.length decreasing_by
      · grind only [= Prod.mk.sizeOf_spec, = app.sizeOf_spec]
      · grind only [= Prod.mk.sizeOf_spec, = app.sizeOf_spec]
      · grind only [= Prod.mk.sizeOf_spec, = iu.sizeOf_spec]
      grind only [= List.length_cons, = List.length_dropLast, #7526]

set_option maxRecDepth 10000
theorem SF.evalsTo_transition (sf : SF α β) (x1 : α) (x2 : α) (xs : List α) (y : β) (sf1 : SF α β) :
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
