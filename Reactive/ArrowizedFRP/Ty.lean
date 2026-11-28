/-! A value of type `Ty` represents a type that can be used as input or output of an `SF` -/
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
