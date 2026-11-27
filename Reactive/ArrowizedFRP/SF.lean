import Reactive.ArrowizedFRP.Ty
inductive SF : Type -> Type -> Type where
  |I (i : Ty) : SF (i.toType) (i.toType)
  |KI (i o : Ty) : SF (i.toType) (o.toType -> o.toType)
  |IU (i o: Ty) : o.toType -> SF (i.toType) (o.toType -> o.toType) -> SF (i.toType) (o.toType)
  |App (i o1 o2 : Ty) : SF (i.toType) (o1.toType -> o2.toType) -> SF (i.toType) (o1.toType) -> SF (i.toType) (o2.toType)
def SF.input : SF α β -> Ty
  |I i1 => i1
  |KI i1 _ => i1
  |IU i1 _ _ _ => i1
  |App i1 _ _ _ _ => i1
@[simp]
theorem SF.input_toType (sf : SF α β) : sf.input.toType = α :=by
  rcases sf<;>simp!

def SF.output : SF α β -> Ty
  |I i1 => i1
  |KI _ o1 => Ty.arrow o1 o1
  |IU _ o1 _ _ => o1
  |App _ _ o2 _ _ => o2
@[simp]
theorem SF.output_toType (sf : SF α β) : sf.output.toType = β  := by
  rcases sf<;>simp!
def SF.compo : SF o1 o2 -> SF i o1 -> SF i o2
  |I _, sf => sf
  |KI _ output, sf =>
    cast (by simp) (KI sf.input output)
  |IU _ output init update, sf => cast (by simp) (IU (sf.input) output init (compo update (cast (by simp) sf)))
  |App input output1 output2 sf1 sf2, sf =>
    have h1 : SF sf.input.toType output2.toType = SF i output2.toType := by
      apply congr
      simp
      eq_refl
    have h2 : SF i input.toType = SF sf.input.toType input.toType := by
      apply congr
      simp
      eq_refl
    let sf' := cast h2 sf
    cast h1 (App (sf.input) output1 output2 (compo sf1  sf') (compo sf2  sf'))



#check Ty.rec

def SF.identity [SupportedType α] : SF α α := cast (by simp) (I (SupportedType.ty α))
def SF.const [SupportedType α] [SupportedType β] (x : β) : SF α β :=
  let i1 := SupportedType.ty α
  let o1 := SupportedType.ty β
  let eqi : α = i1.toType := by unfold i1; simp
  let eqo : β =o1.toType := by unfold o1; simp
  let x1 : (o1.toType) := cast eqo x
  let eqsf : SF (i1.toType) (o1.toType) = SF α β := by rw[eqi,eqo]
  cast eqsf (IU i1 o1 x1 (KI i1 o1))

def SF.iu [SupportedType α] [SupportedType β] (init : β) (update : SF α (β->β)) : SF α β :=
  let i1 := SupportedType.ty α
  let o1 := SupportedType.ty β
  have eqo : β=o1.toType := by simp[o1]
  let init1 : (o1.toType) := cast eqo init
  have equpdate : SF α (β → β) = SF i1.toType (o1.toType → o1.toType) := by
    apply congr
    apply congr
    simp
    simp[i1]
    simp[o1]
  let eqsf : SF i1.toType o1.toType = SF α β := by
    apply congr
    apply congr
    simp
    simp[i1]
    simp[o1]
  cast eqsf (IU i1 o1 init1 (cast equpdate update))




def SF.app [SupportedType i] [SupportedType o1] [SupportedType o2] (f : SF i (o1 -> o2)) (x: SF i o1) : SF i o2 :=
  let input := SupportedType.ty i
  let output1 := SupportedType.ty o1
  let output2 := SupportedType.ty o2
  have eqx : SF i o1 = SF input.toType output1.toType := by
    apply congr
    apply congr
    simp
    simp [input]
    simp [output1]
  have eqf : SF i (o1 → o2) = SF input.toType (output1.toType → output2.toType) := by
    apply congr
    apply congr
    simp
    simp [input]
    simp [output1]
    simp [output2]
  have eqapp : SF input.toType output2.toType = SF i o2 := by
    apply congr
    simp [input]
    simp[output2]
  cast eqapp (App input output1 output2 (cast eqf f) (cast eqx x))

def SF.denotationRToL (last : α) (previous : List α) : SF α β -> β
  |I _ => last
  |KI _ o => @id (o.toType)
  |App _ _ _ f x => (f.denotationRToL last previous) (x.denotationRToL last previous)
  |IU i o init update => update.denotationRToL last previous (match previous with
     |[] => init
     |(x :: xs) => (IU i o init update).denotationRToL x xs )
