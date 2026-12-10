
import Mathlib.Data.List.Induction
import Mathlib.Tactic.ApplyAt
import Aesop

/-! A module that deals with both `Exp`sthat represents expression that may have
a non time-varying value. An `Exp α` may be evaluated to a unique value of type `α`.
 And `SF`sthat represents Stream Functions (or state-machines)
that take an input, prints an output value and transitions to a new `SF`.
An `SF` is formed by combining `Exp`s and an `Exp` can be formed using `SF`s.
Indeed, `SF α (α ⊕ β)` i.e an `SF` with input of type `α` and output of type `α ⊕ β`
can be turned into a loop, feeding back the output until printing a `Sum.inr x`.
So you can produce an `Exp α`
using the `Exp.task`constructor from a `α × SF α (α ⊕ β)` pair, in the case of infinite loop,
the resulting `Exp α` may evals to nothing.
-/
mutual
  inductive Exp : Type -> Type 1 where
  |value {α}: α -> Exp α
  |app {α β} : Exp (α → β) -> Exp α -> Exp β
  |task {α β} : Exp α -> SF α (Sum α β) -> Exp β
  inductive SF : Type -> Type -> Type 1 where
    |arr {α β} : Exp (α → β) -> SF α β
    |app {α β ty3} : SF α (β → ty3)
       -> SF α β-> SF α ty3
    |iu {α β} : Exp β -> SF α ((β → β)) ->
     SF α β

end

inductive Result : Type 1
  |eval {α : Type}: Result
  |print  { α β : Type}: Result
  |transition {α β : Type} : Result

@[simp]
def Result.input : Result -> Type 1
  |@eval α => Exp α
  |@print α β => SF α β × α
  |@transition α β => SF α β × α
@[simp]
def Result.output : Result -> Type 1
  |@eval α => PLift α
  |@print _ β => Exp β
  |@transition α β => SF α β

inductive Sound : (r : Result) -> r.input -> r.output -> Prop
  |sound_value : Sound Result.eval (Exp.value x) (PLift.up x)
  |sound_eval_app : Sound Result.eval f (PLift.up f1)
    -> Sound Result.eval x (PLift.up x1)
    -> Sound Result.eval  (Exp.app f x) (PLift.up (f1 x1))
  |sound_task_inr {sf : SF α (α ⊕ β)}  :
      Sound Result.eval x (PLift.up x1)
      -> Sound Result.print (sf,x1) x2
     -> Sound Result.eval x2 (PLift.up (Sum.inr y))
    -> Sound Result.eval (Exp.task x sf) (PLift.up y)
  |sound_task_inl {sf sf1 : SF α (α ⊕ β)}   :
    Sound Result.eval x (PLift.up x1)
    -> Sound Result.print (sf,x1) x2
    -> Sound Result.eval x2 (PLift.up (Sum.inl x3))
    -> Sound Result.transition (sf,x3) sf1
    -> Sound Result.eval (Exp.task (Exp.value x3) sf1) y
    -> Sound Result.eval (Exp.task x sf) y
  |sound_print_arr : Sound Result.print (SF.arr f,x) (Exp.app f (Exp.value x))
  |sound_print_app {input : α}: Sound (Result.print) (f,input) f1
    -> Sound Result.print (x,input) x1
    -> Sound Result.print (SF.app f x,input) (Exp.app f1 x1)
  |sound_print_iu {update : SF α (β -> β)} {init : Exp β} {input : α} {init1 : β} :
    Sound Result.print (update,input) f1
    -> Sound Result.print (SF.iu init update,input) (Exp.app f1 init)
  |sound_transition_arr{input : α} : Sound Result.transition (SF.arr f, input) (SF.arr f)
  |sound_transition_app {input : α} : Sound Result.transition (f,input) f1
    -> Sound Result.transition (x,input) x1
    -> Sound Result.transition (SF.app f x, input) (SF.app f1 x1)
  |sound_transition_iu {init : Exp β} {update update1 : SF α (β -> β)} {input : α} {init1 : Exp β} :
    Sound Result.print (SF.iu init update,input) init1
    -> Sound Result.transition (update,input) update1
    -> Sound Result.transition (SF.iu init update,input) (SF.iu init1 update1)

theorem Sound.sound_fn (r : Result) (x : r.input) (y1 y2 : r.output) :
  Sound r x y1 -> Sound r x y2 -> y1 = y2 := by
    intro h1 h2
    induction h1 <;> cases h2 <;> grind
