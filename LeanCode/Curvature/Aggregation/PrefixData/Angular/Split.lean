import Curvature.Aggregation.PrefixData.Angular.FirstOrder
import Curvature.Optical.MassiveShear.ShearRow

/-!
# The Borel split of the shear on the signed prefixes

For `st:fd147-3:rays`. The fields `X° = χ₀X + (1-χ₀)χ̂` and `Y° = χ₀Y` of the recorded massive split
are jointly Borel in the point and the angle, since the split is continuous in every chart of the
sphere up to both caps. Their spatial slots have the observer lengths of the record, so the split
bounds of the transport data hold for one split on every cap and at every centre.
-/

open Manifold IsManifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Chart (Form)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional
open Tensor (ComplexTensor)

section Fields
variable {J : Time.Domain}

/-- The coordinate vectors of a smooth chart are continuous. -/
theorem frame_continuous {χ : OpenPartialHomeomorph Space Space}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space) (v : Space) :
    ContinuousOn (fun x : Space => fderiv ℝ χ.symm (χ x) v) χ.source := by
  have h : ContDiffOn ℝ ∞ χ.symm χ.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
  have hd : ContinuousOn (fderiv ℝ χ.symm) χ.target :=
    h.continuousOn_fderiv_of_isOpen χ.open_target (by simp)
  exact (hd.comp χ.continuousOn fun x hx => χ.map_source hx).clm_apply continuousOn_const

/-- The components of the spatial slots in the coordinate vectors of a smooth chart. -/
theorem component_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {χ : OpenPartialHomeomorph E E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ E) {x : E} (hx : x ∈ χ.source)
    (b : Module.Basis (Fin 3) ℝ E) (F : Form (ℝ × E)) (I : Tensor.Index (Fin 3) 0 2) :
    Tensor.complexComponents (V := E) (Atlas.coordinateBasis hχ hx b) (TransportCap.spatial F) I =
      (F (0,fderiv ℝ χ.symm (χ x) (b (I.2 0))) (0,fderiv ℝ χ.symm (χ x) (b (I.2 1))) : ℂ) := by
  let c : Module.Basis (Fin 3) ℝ E := Atlas.coordinateBasis hχ hx b
  have hi (i : Fin 3) : c i = fderiv ℝ χ.symm (χ x) (b i) :=
    congrArg (fun L : E →L[ℝ] E => L (b i)) mfderiv_eq_fderiv
  have hs : Tensor.complexComponents c (TransportCap.spatial F) I =
      (F (0,c (I.2 0)) (0,c (I.2 1)) : ℂ) := TransportCap.spatial_components c _ I
  refine hs.trans ?_
  rw [hi,hi]

/-- A jointly continuous field of forms has Borel spatial slots. -/
theorem borel_spatial {F : Event → Sphere → Form Event}
    (hF : ContinuousOn (fun z : Event × Sphere => F z.1 z.2) ((J.carrier ×ˢ univ) ×ˢ univ)) :
    TransportCap.BorelTensor J univ fun p θ => TransportCap.spatial (F p θ) := by
  intro χ hχ b I
  have hs : ((J.carrier ×ˢ χ.source) ×ˢ (univ : Set Sphere)) ⊆ (J.carrier ×ˢ univ) ×ˢ univ :=
    prod_mono (prod_mono le_rfl (subset_univ _)) le_rfl
  have hb (v : Space) : ContinuousOn (fun z : Event × Sphere =>
      ((0:ℝ),fderiv ℝ χ.symm (χ z.1.2) v)) ((J.carrier ×ˢ χ.source) ×ˢ univ) :=
    continuousOn_const.prodMk ((frame_continuous hχ v).comp
      (continuous_snd.comp continuous_fst).continuousOn fun z hz => hz.1.2)
  have hg := ((hF.mono hs).clm_apply (hb (b (I.2 0)))).clm_apply (hb (b (I.2 1)))
  have hm := Complex.measurable_ofReal.comp (continuousOn_iff_continuous_restrict.mp hg).measurable
  exact Eq.mpr (congrArg Measurable (funext fun z =>
    component_eq hχ z.property.1.2 b (F z.val.1 z.val.2) I)) hm

/-- Tensors which agree on the slab and on the parameters are Borel together. -/
theorem borel_congr {B : Set Sphere} {F G : Event → Sphere → ComplexTensor Space 0 2}
    (h : TransportCap.BorelTensor J B F)
    (he : ∀ p : Event, p.1 ∈ J.carrier → ∀ θ ∈ B, F p θ = G p θ) :
    TransportCap.BorelTensor J B G := fun χ hχ b I =>
  Eq.mp (congrArg Measurable (funext fun z => congrArg (fun T =>
    Tensor.complexComponents (Atlas.coordinateBasis hχ z.property.1.2 b) T I)
      (he _ z.property.1.1 _ z.property.2))) (h χ hχ b I)

theorem spatial_add (F G : Form Event) :
    TransportCap.spatial (F + G) = TransportCap.spatial F + TransportCap.spatial G := by
  have h : F + G = F - (-1:ℝ) • G := by module
  rw [h,TransportCap.spatial_sub,TransportCap.spatial_smul]
  module

/-- A screen tensor vanishes if one of its arguments is T. -/
theorem screen_time {D : NormalSlab J Space Space} (P : SpherePhase D) {q : Event}
    (hq : q.1 ∈ J.carrier) (θ : Sphere) {F : Event [×2]→L[ℝ] ℝ}
    (hF : AngularGeometry.pull (P.proj q θ) F = F) (m : Fin 2 → Event) (i : Fin 2)
    (hi : m i = D.T q) : F m = 0 := by
  have hT : P.proj q θ (D.T q) = 0 := (P.laws hq (mem_univ θ)).proj_T
  rw [← hF,pull_apply]
  exact ContinuousMultilinearMap.map_coord_zero F i (by rw [hi,hT])

/-- The spatial slots of a tensor which vanishes on T have its observer length. -/
theorem slots_length {D : NormalSlab J Space Space} {q : Event} (hq : q.1 ∈ J.carrier)
    {F : Event [×2]→L[ℝ] ℝ} (hF : ∀ (m : Fin 2 → Event) i, m i = D.T q → F m = 0) :
    TransportCap.tensorLength D q (slots F,0) = PhaseSlab.size D q F := by
  have h := Canonical.length_spatial (D := D) hq (untwo F)
  rw [two_untwo] at h
  exact h.trans (Canonical.size_slice hq hF).symm

end Fields

/-- The field `X` of a massive split is jointly continuous in the point and the angle. -/
theorem split_continuous {S : ℝ} {G : MassiveShear.Geometry S}
    {U : Event → Sphere → Event [×2]→L[ℝ] ℝ} {W : Event → Sphere → Event [×1]→L[ℝ] ℝ}
    (H : G.ShearSplit U W) :
    ContinuousOn (fun z : Event × Sphere => U z.1 z.2) ((Icc 0 S ×ˢ univ) ×ˢ univ) := by
  rintro ⟨p,θ⟩ hz
  let ψ := chartAt (EuclideanSpace ℝ (Fin 2)) θ
  have h := (H.regular ψ (chart_mem_maximalAtlas θ)).1.cont
  let g (z : Event × Sphere) : ℝ × (Space × EuclideanSpace ℝ (Fin 2)) :=
    (z.1.1,(z.1.2,ψ z.2))
  have hg : ContinuousOn g ((Icc 0 S ×ˢ univ) ×ˢ ψ.source) :=
    (continuous_fst.comp continuous_fst).continuousOn.prodMk
      ((continuous_snd.comp continuous_fst).continuousOn.prodMk
        (ψ.continuousOn.comp continuous_snd.continuousOn fun z hz => hz.2))
  have hm : MapsTo g ((Icc 0 S ×ˢ univ) ×ˢ ψ.source)
      (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target)) :=
    fun z hz => ⟨hz.1.1,mem_univ _,ψ.map_source hz.2⟩
  have h₁ : ContinuousOn (fun z : Event × Sphere => U z.1 z.2) ((Icc 0 S ×ˢ univ) ×ˢ ψ.source) :=
    (h.comp hg hm).congr fun z hz => by
      change U z.1 z.2 = U z.1 (ψ.symm (ψ z.2))
      rw [ψ.left_inv hz.2]
  refine (h₁ (p,θ) ⟨hz.1,mem_chart_source _ θ⟩).mono_of_mem_nhdsWithin ?_
  have hn : (univ : Set Event) ×ˢ ψ.source ∈ 𝓝 (p,θ) :=
    (isOpen_univ.prod ψ.open_source).mem_nhds ⟨mem_univ _,mem_chart_source _ θ⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hn] with z h₂ h₃
  exact ⟨h₂.1,h₃.2⟩

section Shear
variable {S Λ η C : ℝ} {B : Buffer.BufferSlab S Λ} {ι : Space → ℝ}
    {U : Event → Sphere → Event [×2]→L[ℝ] ℝ} {W : Event → Sphere → Event [×1]→L[ℝ] ℝ}

theorem slots_sub (F G : Event [×2]→L[ℝ] ℝ) : slots (F - G) = slots F - slots G := by
  have h := congrArg Prod.fst (TransportCap.spatial_sub (untwo F) (untwo G))
  rw [← map_sub] at h
  exact h

theorem slots_combine (a b : ℝ) (F G : Event [×2]→L[ℝ] ℝ) :
    ((slots (a • F + b • G),0) : ComplexTensor Space 0 2) =
      a • TransportCap.spatial (untwo F) + b • TransportCap.spatial (untwo G) := by
  change TransportCap.spatial (untwo (a • F + b • G)) = _
  rw [map_add,map_smul,map_smul,spatial_add,TransportCap.spatial_smul,TransportCap.spatial_smul]

theorem inner_slots (q : Event) (θ : Sphere) :
    ((slots (B.innerShear ι U q θ),0) : ComplexTensor Space 0 2) =
      ι q.2 • TransportCap.spatial (untwo (U q θ)) +
        (1 - ι q.2) • TransportCap.spatial (PhaseSlab.chiHat B.phase q θ) := by
  rw [Buffer.BufferSlab.innerShear,slots_combine,untwo_two]

theorem rest_slots (q : Event) (θ : Sphere) :
    ((slots (B.restShear ι U q θ),0) : ComplexTensor Space 0 2) =
      ι q.2 • TransportCap.spatial (PhaseSlab.chiHat B.phase q θ) +
        (-ι q.2) • TransportCap.spatial (untwo (U q θ)) := by
  have h : B.restShear ι U q θ =
      ι q.2 • two (PhaseSlab.chiHat B.phase q θ) + (-ι q.2) • U q θ := by
    rw [Buffer.BufferSlab.restShear]
    module
  rw [h,slots_combine,untwo_two]

/-- The two fields of the split have the sum `χ̂` in the spatial slots. -/
theorem shear_slots (q : Event) (θ : Sphere) :
    ((slots (B.innerShear ι U q θ) + slots (B.restShear ι U q θ),0) : ComplexTensor Space 0 2) =
      TransportCap.spatial (PhaseSlab.chiHat B.phase q θ) := by
  have h : ((slots (B.innerShear ι U q θ) + slots (B.restShear ι U q θ),0) :
      ComplexTensor Space 0 2) = (slots (B.innerShear ι U q θ),0) +
        (slots (B.restShear ι U q θ),0) := Prod.ext rfl (add_zero _).symm
  rw [h,inner_slots,rest_slots]
  module

/-- The two fields vanish if one argument is T. -/
theorem shear_time (H : B.ShearBounds ι U η C W) {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere)
    (m : Fin 2 → Event) (i : Fin 2) (hi : m i = B.slab.T q) :
    B.innerShear ι U q θ m = 0 ∧ B.restShear ι U q θ m = 0 := by
  have h₁ : two (PhaseSlab.chiHat B.phase q θ) m = 0 := screen_time B.phase hq θ
    ((MassiveShear.chiHat_screen B.phase).screen q hq θ (mem_univ θ)) m i hi
  have h₂ : U q θ m = 0 := screen_time B.phase hq θ (H.split.screen₂ q hq θ) m i hi
  constructor
  · change ι q.2 * U q θ m + (1 - ι q.2) * two (PhaseSlab.chiHat B.phase q θ) m = 0
    rw [h₁,h₂,mul_zero,mul_zero,add_zero]
  · change ι q.2 * (two (PhaseSlab.chiHat B.phase q θ) m - U q θ m) = 0
    rw [h₁,h₂,sub_zero,mul_zero]

/-- The slots of the two fields are jointly Borel on the slab. -/
theorem shear_borel (H : B.ShearBounds ι U η C W) (hι : Continuous ι) :
    TransportCap.BorelTensor (Time.Domain.closedInterval B.pos) univ
        (fun q θ => (slots (B.innerShear ι U q θ),0)) ∧
      TransportCap.BorelTensor (Time.Domain.closedInterval B.pos) univ
        fun q θ => (slots (B.restShear ι U q θ),0) := by
  have hU : TransportCap.BorelTensor (Time.Domain.closedInterval B.pos) univ
      fun q θ => TransportCap.spatial (untwo (U q θ)) :=
    borel_spatial (untwo.continuous.comp_continuousOn (split_continuous H.split))
  have hχ : TransportCap.BorelTensor (Time.Domain.closedInterval B.pos) univ
      fun q θ => TransportCap.spatial (PhaseSlab.chiHat B.phase q θ) := by
    have h := (TransportCap.borel_chi B.phase).combine (TransportCap.borel_screen B.phase)
      (x := fun _ => 1) (y := fun z => -(PhaseSlab.tau B.phase z.1 z.2 / 2)) measurable_const
        ((TransportCap.joint_borel (TransportCap.joint_tau B.phase)).div_const 2).neg
    refine borel_congr h fun q _ θ _ => ?_
    change _ = TransportCap.hatSlots B.phase q θ
    rw [TransportCap.chiSlots_split B.phase q θ]
    module
  have h₁ : Measurable (((PhaseSlab.space (Time.Domain.closedInterval B.pos) Space) ×ˢ
      (univ : Set Sphere)).restrict fun z : Event × Sphere => ι z.1.2) :=
    (hι.comp (continuous_snd.comp continuous_fst)).measurable.comp measurable_subtype_coe
  have h₂ : Measurable (((PhaseSlab.space (Time.Domain.closedInterval B.pos) Space) ×ˢ
      (univ : Set Sphere)).restrict fun z : Event × Sphere => 1 - ι z.1.2) :=
    measurable_const.sub h₁
  have h₃ : Measurable (((PhaseSlab.space (Time.Domain.closedInterval B.pos) Space) ×ˢ
      (univ : Set Sphere)).restrict fun z : Event × Sphere => -ι z.1.2) := h₁.neg
  exact ⟨borel_congr (hU.combine hχ h₁ h₂) fun q _ θ _ => (inner_slots q θ).symm,
    borel_congr (hχ.combine hU h₁ h₃) fun q _ θ _ => (rest_slots q θ).symm⟩

/-- The pointwise bound of the first field. -/
theorem inner_le (H : B.ShearBounds ι U η C W) (hC : 0 ≤ C * η) {q : Event}
    (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    PhaseSlab.size B.slab q (B.innerShear ι U q θ) ≤ C * η := by
  have h := (le_iSup₂_of_le (f := fun (p : Event) (_ : p ∈ Icc 0 S ×ˢ (univ : Set Space)) =>
    ⨆ σ, ‖PhaseSlab.size B.slab p (B.innerShear ι U p σ)‖ₑ) q ⟨hq,mem_univ _⟩
      (le_iSup_of_le θ le_rfl)).trans ((le_self_add.trans le_self_add).trans (H.inner θ))
  rw [Real.enorm_eq_ofReal (PhaseSlab.size_nonneg _ _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp h

end Shear

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace Base.IsSigned
variable {C : IndividualChoices p} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} {D : Domain C.toDomainChoices X} {κ : IndividualCaps C}
    {K H Ksh : ℝ} {hK : 1 ≤ K} {σ : Sign}
    {Z : SignedPrefix (C.signedChoices hK κ.caps) X.S X.record.q.η}
    (hZ : X.IsSigned D.labels.toLabelCharts hK κ.system σ Z)
include hZ

/-- The trace-free part of `χ` is the one of `u_-`. -/
theorem hat_eq {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
    Z.transport.hat q θ = TransportCap.spatial (PhaseSlab.chiHat X.phase q θ) :=
  congrArg TransportCap.spatial (hZ.same.chiHat hq θ)

/-- The length of the slots of a tensor which vanishes on T is its observer length. -/
theorem size_slots {q : Event} (hq : q.1 ∈ Icc 0 X.S) {F : Event [×2]→L[ℝ] ℝ}
    (hF : ∀ (m : Fin 2 → Event) i, m i = X.T.slab.T q → F m = 0) :
    Z.transport.size q (slots F,0) = PhaseSlab.size X.T.slab q F := by
  refine Eq.trans ?_ (slots_length hq hF)
  exact congrArg (fun T : TransportedDatum X.S =>
    TransportCap.tensorLength T.slab q (slots F,0)) hZ.datum

/-- The spacetime volume is the one of the product. -/
theorem volume_eq : Z.transport.V = PhaseSlab.slabVolume X.T.slab :=
  congrArg (fun T : TransportedDatum X.S => PhaseSlab.slabVolume T.slab) hZ.datum

/-- **The split of the transport data.** The slots of the fields `X°` and `Y°` of a recorded shear
split are a Borel split of `χ̂` on every cap of the aperture `c_*`, with one constant `K_sh`. -/
theorem split (R : PrefixRows H X D) (h₀ : H ≤ Ksh) (h₁ : C.tests.shear ≤ Ksh)
    {U : Event → Sphere → Event [×2]→L[ℝ] ℝ} {W : Event → Sphere → Event [×1]→L[ℝ] ℝ}
    (B : (D.uniform.buffer minus).ShearBounds C.χ₀ U X.record.q.η C.tests.shear W)
    (b : TransportCap.Cap Z.transport) : b.Split X.record.q.η Ksh
      (fun q θ => slots ((D.uniform.buffer minus).innerShear C.χ₀ U q θ))
      (fun q θ => slots ((D.uniform.buffer minus).restShear C.χ₀ U q θ)) := by
  have hη : 0 ≤ X.record.q.η := (Domain.size_mem (X := X)).1.le
  have hC : C.tests.shear * X.record.q.η ≤ Ksh * X.record.q.η := mul_le_mul_of_nonneg_right h₁ hη
  have hB := shear_borel B C.cutoffs_spec.1.1.continuous
  have hX {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
      Z.transport.size q (slots ((D.uniform.buffer minus).innerShear C.χ₀ U q θ),0) =
        PhaseSlab.size X.T.slab q ((D.uniform.buffer minus).innerShear C.χ₀ U q θ) :=
    hZ.size_slots hq fun m i hi => (shear_time B hq θ m i hi).1
  have hY {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
      Z.transport.size q (slots ((D.uniform.buffer minus).restShear C.χ₀ U q θ),0) =
        PhaseSlab.size X.T.slab q ((D.uniform.buffer minus).restShear C.χ₀ U q θ) :=
    hZ.size_slots hq fun m i hi => (shear_time B hq θ m i hi).2
  have hslab {f g : Event → ℝ} (hf : ∀ q : Event, q.1 ∈ Icc 0 X.S → f q = g q) (r : ℝ≥0∞) :
      eLpNorm f r Z.transport.V = eLpNorm g r (PhaseSlab.slabVolume X.T.slab) := by
    rw [← hZ.volume_eq]
    exact eLpNorm_congr_ae (Z.transport.ae_slab.mono hf)
  refine ⟨hB.1.mono (subset_univ _),hB.2.mono (subset_univ _),fun q hq θ _ => ?_,
    fun q hq θ _ => ?_,?_,?_,fun θ hθ r hr => ?_⟩
  · exact (hZ.hat_eq hq θ).trans
      (shear_slots (B := D.uniform.buffer minus) (ι := C.χ₀) (U := U) q θ).symm
  · rw [hX hq θ]
    exact (inner_le B (mul_nonneg C.tests.shear_pos.le hη) hq θ).trans hC
  · exact hZ.own_cap b (fun q hq θ => hZ.chi_length hq θ) fun θ _ v =>
      (ownNorm_le_iff.mp (R.own 3 6 (by norm_num) le_rfl) θ (mem_univ θ) v).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₀ hη))
  · exact (hslab (fun q hq => hY hq b.ν) 6).trans_le
      ((B.rest_volume b.ν).trans (ENNReal.ofReal_le_ofReal hC))
  · refine (hslab (fun q hq => ?_) r).trans_le ((B.rest_increment r hr θ b.ν).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul hC (b.mem_cap.mp hθ) (norm_nonneg _)
        (mul_nonneg (C.tests.shear_pos.le.trans h₁) hη))))
    rw [← slots_sub]
    exact hZ.size_slots hq fun m i hi => by
      rw [_root_.sub_apply,(shear_time B hq θ m i hi).2,(shear_time B hq b.ν m i hi).2,sub_zero]

end Base.IsSigned
end Curvature.Aggregation.PrefixData
