
import Mathlib.Data.List.Induction
import Mathlib.Tactic.ApplyAt
import Aesop

/-! Module about expressions which may not denote-/
inductive Exp : Type -> Type 1 where
|value {α}: α  -> Exp α
|app  : Exp (α → β) -> Exp α -> Exp β
|task : Exp α -> Exp (α-> (α ⊕ β)) -> Exp α

inductive Exp.evalsTo : Exp α -> α -> Prop where
  |evalsTo_value : evalsTo (.value x) x
  |evalsTo_app : evalsTo f f1 -> evalsTo x x1 -> evalsTo (.app f x) (f1 x1)
  |evalsTo_task_inr : evalsTo x x1 -> evalsTo f f1
    -> (f1 x1) = Sum.inr y -> evalsTo (.task x f) y
  |evalsTo_task_inl : evalsTo x x1 -> evalsTo f f1
    -> (f1 x1 = Sum.inl y) -> evalsTo (.task (.value y) f) z -> evalsTo (.task x f) z

theorem Exp.evalsTo_fn (exp : Exp α) (x1 x2 : α) :
  exp.evalsTo x1 -> exp.evalsTo x2 -> x1 = x2 := by
    intros h1 h2
    induction h1 with
    |evalsTo_value =>
      cases h2
      eq_refl
    |evalsTo_app h11 h12 ih1 ih2 =>
      cases h2
      apply congr
      ·apply ih1
       assumption
      apply ih2
      assumption
    |evalsTo_task_inl h1 h3 h4 h5 ih1 ih2 ih3 =>
      cases h2
      ·rename_i x4 x3 y1 y z f3 f2 h8 f1 h7 h6
       have h9 : f1=f2 := by
        apply ih2
        assumption
       subst h9
       have h10 : x3=z := by
        apply ih1
        assumption
       subst h10
       have h11 : Sum.inl y1 = Sum.inr x2 := by
        rwa [← h4]
       contradiction
      apply ih3
      rename_i α x5 x4 β f f2 y1 z x3 y f1 h9 h8 h7 h6
      have h9 : f2 = f1 := ih2 f1 h7
      subst h9
      have h10 : x4 = x3 := ih1 x3 h8
      subst h10
      have h11 : @Sum.inl α β y1 = Sum.inl y := by
        rwa [← h4]
      injection h11 with val_eq
      subst val_eq
      assumption
    |evalsTo_task_inr h1 h2 h3 ih1 ih2 =>
      cases h2
      ·rename_i α x4 x3 f4 f3 f2 y f1 h6 h5 h4
       have h7 := ih2 f1 h5
       subst h7
       have h8 := ih1 y h6
       simp_all only [Sum.inr.injEq]
      rename_i α x6 x5 x4 x3 f4 f3 f2 y f1 h6 h5 h4
      have h7 := ih2 y h5
      subst h7
      have h8 := ih1 f3 h6
      subst h8
      simp_all only [reduceCtorEq]
