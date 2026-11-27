/-- A value of type `Ty` represents a type that can be used as input or output of an `SF1` -/
inductive Ty : Type where
  |int : Ty
  |prod : Ty -> Ty -> Ty
  |arrow : Ty -> Ty -> Ty

def Ty.toType
  |int => Int
  |prod x y => x.toType × y.toType
  |arrow x y => x.toType -> y.toType

theorem Ty.arrow_toType : (toType t1 -> toType t2) = toType (arrow t1 t2) := by
  simp!
class SupportedType (T:Type) where
  ty : Ty
  prop : ty.toType = T

@[simp]
theorem SupportedType.ty_toType [SupportedType T] : (SupportedType.ty T).toType = T := by
  rw [SupportedType.prop]
instance : SupportedType Int where
  ty := Ty.int
  prop := by eq_refl

instance [STα : SupportedType α] [STβ : SupportedType β] : SupportedType (α × β) where
  ty := Ty.prod STα.ty STβ.ty
  prop := by simp!

instance [STα : SupportedType α] [STβ : SupportedType β] : SupportedType (α -> β) where
  ty := Ty.arrow STα.ty STβ.ty
  prop := by simp!
