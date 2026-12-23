import Curvature.LowReference.ExportTransfer.Bounds
import Curvature.LowReference.ExportTransfer.Statement

/-!
# The export and its normalized member at corresponding points

For `st:fd180-7:cartan`. At the time `τ` of the export and the original label x the normalized
member has the point with the time `qτ` and the same label. The frame derivatives of corresponding
scalars and all entries of the connection agree at these points up to the signs `s_μ` of the frame
vectors, so `A_μ^q = s_μ Q A_μ Q`. The leaves have the same metric in the labels and the change of
the clock preserves the Lebesgue measure.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.ExportTransfer

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Cartan (Potential)
open Connection (D Setting)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Export (domain_iff frameSign frameSign_square frameSign_succ sign_cancel
  sign_cases signedPotential_entry connection_sign)
open LowReference.Selected
open Optical.Lapse (slab)
open Optical.Lapse.Labels (A_push D_push)
open Recovery (FramedProduct FramedSlab)
open Registration.UnitTime (domain sign)
open SliceMeasurable (timeMeasure)
open Strategy.NormalGraph (label_level label_product)
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

/-! ### Time -/

/-- The multiplication with the sign preserves the Lebesgue measure. -/
theorem sign_preserving (b : Bool) : MeasurePreserving (fun τ : ℝ => sign b * τ) volume volume := by
  rcases sign_cases b with h | h
  · rw [h]
    simp_rw [one_mul]
    exact .id volume
  · rw [h]
    simp_rw [neg_one_mul]
    exact Transport.reflection

/-- The change of the clock preserves the measures of both intervals. -/
theorem clock_preserving (b : Bool) : MeasurePreserving (clockTime b)
    (volume.comap (Subtype.val : domain b → ℝ)) (volume.comap (Subtype.val : Icc (0:ℝ) 1 → ℝ)) := by
  refine ⟨(clockTime b).measurable,Measure.ext fun s hs => ?_⟩
  have h₁ : MeasurableEmbedding (Subtype.val : domain b → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have h₂ : MeasurableEmbedding (Subtype.val : Icc (0:ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [Measure.map_apply (clockTime b).measurable hs,h₁.comap_apply,h₂.comap_apply]
  have he : (Subtype.val : domain b → ℝ) '' (clockTime b ⁻¹' s) =
      (fun τ : ℝ => sign b * τ) ⁻¹' (Subtype.val '' s) := by
    ext τ
    constructor
    · rintro ⟨τ,hτ,rfl⟩
      exact ⟨clockTime b τ,hτ,rfl⟩
    · rintro ⟨r,hr,he⟩
      have he' : r.val = sign b * τ := he
      have hτ : τ ∈ (domain b).carrier := (domain_iff b τ).mpr (by
        rw [← he']
        exact r.property)
      refine ⟨⟨τ,hτ⟩,?_,rfl⟩
      have h₃ : clockTime b ⟨τ,hτ⟩ = r := Subtype.ext he'.symm
      change clockTime b ⟨τ,hτ⟩ ∈ s
      rw [h₃]
      exact hr
  rw [he]
  exact (sign_preserving b).measure_preimage (h₂.measurableSet_image.mpr hs).nullMeasurableSet

/-! ### Derivatives with a constant factor -/

section Scalar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem derivative_const {f : M → ℝ} (hf : SmoothScalar I f) (Y : ∀ p : M, TangentSpace I p)
    (c : ℝ) (p : M) : D I Y (fun q => c * f q) p = c * D I Y f p := by
  have h₁ : MDifferentiableAt I 𝓘(ℝ,ℝ) f p :=
    (Coarea.scalar_contMDiff hf).mdifferentiable (by simp) p
  have h₂ := DFunLike.congr_fun (mvfderiv_mul (mdifferentiableAt_const (c := c)) h₁) (Y p)
  refine h₂.trans ?_
  have h₃ : mvfderiv I (fun _ : M => c) p = 0 := mvfderiv_const c
  rw [h₃,smul_zero,add_zero]
  rfl

end Scalar

/-! ### The correspondence -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {Q : InputChoices p} {N : BufferNumbers} {D₁ : PreparedInput Q}
  {R : SelectedProduct.{u} N D₁ 1}
  {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
  {C₀ : Setting I₀ g₀ t₀} {P : FramedProduct C₀ 0 1 2} {B₀ : Potential I₀ M₀}

/-- The level of the export at the time `τ` in the original labels. -/
theorem signed_level (R : SelectedProduct.{u} N D₁ 1) (b : Bool) (τ : domain b) :
    Connection.Level A₄ S₃ (R.signedClock b) τ.val (signedLeaf R b τ) := by
  have L := label_level (label_product R.positive R.development R.framed.smooth)
    ⟨sign b * τ.val,(domain_iff b τ.val).mp τ.property⟩
  refine ⟨L.atlas,L.embedding,L.smooth,L.extension,L.injective,?_⟩
  refine L.full.trans (Set.ext fun q => ?_)
  change R.t q = sign b * τ.val ↔ sign b * R.t q = τ.val
  constructor
  · intro h
    rw [h,sign_cancel]
  · intro h
    rw [← h,sign_cancel]

namespace Member

/-- The point `(qτ,x)` of the forward product. -/
theorem mem_time (b : Bool) (z : domain b × X) : (sign b * z.1.val,z.2) ∈ slab 1 :=
  ⟨(domain_iff b z.1.val).mp z.1.property,mem_univ _⟩

/-- The frame derivatives on the member and on the forward product, without a change of signs. -/
theorem forward_derivative (h : Member R P B₀) {f₀ : M₀ → ℝ} {f : R.M → ℝ}
    (h₀ : SmoothScalar I₀ f₀) (h₁ : SmoothScalar A₄ f) {a : ℝ}
    (he : ∀ z ∈ slab 1, f (R.F z) = a * f₀ (P.point z)) (μ : Fin 4) {z : Bel.ChartPoint}
    (hz : z ∈ slab 1) :
    D A₄ (R.slab.setting.e μ) f (R.F z) = a * D I₀ (C₀.e μ) f₀ (P.point z) := by
  have hL := label_product R.positive R.development R.framed.smooth
  have h₂ : SmoothScalar I₀ fun q => a * f₀ q := (SmoothScalar.constant a).mul h₀
  have k₁ := D_push (P := hL) (C := R.slab.setting) h₁ (f := fun y => f (R.F y))
    (fun _ _ => rfl) hz μ
  have k₂ := D_push (P := P.normalProduct) (C := C₀) h₂ (f := fun y => f (R.F y)) he hz μ
  have k₃ : (Recovery.AtomData.labels P).e μ z = R.product.e μ z := h.product.e μ hz
  refine k₁.symm.trans ((congrArg (fderivWithin ℝ (fun y => f (R.F y)) (slab 1) z) k₃.symm).trans
    (k₂.trans (derivative_const h₀ _ a _)))

/-- The matrices of the connection on the member and on the forward product. -/
theorem forward_connection (h : Member R P B₀) (μ : Fin 4) {z : Bel.ChartPoint}
    (hz : z ∈ slab 1) : R.slab.setting.A μ (R.F z) = C₀.A μ (P.point z) := by
  have hL := label_product R.positive R.development R.framed.smooth
  have k₁ := A_push (P := hL) (C := R.slab.setting) hz μ
  have k₂ := A_push (P := P.normalProduct) (C := C₀) hz μ
  exact k₁.symm.trans ((h.product.A μ hz).symm.trans k₂)

/-- The export and its normalized member are matched with the signs `s₀ = q` and `s_i = 1` along the
points `X(qτ,x)`. In particular `A_μ^q = s_μ Q A_μ Q`. -/
theorem matched (h : Member R P B₀) (b : Bool) : Matched C₀ (R.exportSetting b)
    (firstPoint P.leaf (clockTime b)) (secondPoint (signedLeaf R b)) (frameSign b) where
  square := frameSign_square b
  spatial := frameSign_succ b
  derivative {f₀ f} h₀ h₁ a ha μ z := by
    have hp (z : domain b × X) : firstPoint P.leaf (clockTime b) z =
        P.point (sign b * z.1.val,z.2) := (P.point_leaf (clockTime b z.1) z.2).symm
    have he : ∀ y ∈ slab 1, f (R.F y) = a * f₀ (P.point y) := fun y hy => by
      have hτ : sign b * y.1 ∈ (domain b).carrier := (domain_iff b _).mpr (by
        rw [sign_cancel]
        exact hy.1)
      have hy' : (sign b * (sign b * y.1),y.2) = y := Prod.ext (sign_cancel b y.1) rfl
      have k := ha (⟨sign b * y.1,hτ⟩,y.2)
      rw [hp] at k
      change f (R.F (sign b * (sign b * y.1),y.2)) =
        a * f₀ (P.point (sign b * (sign b * y.1),y.2)) at k
      rwa [hy'] at k
    have k := h.forward_derivative h₀ h₁ he μ (mem_time b z)
    rw [hp]
    have hs : D A₄ ((R.exportSetting b).e μ) f (R.F (sign b * z.1.val,z.2)) =
        frameSign b μ * D A₄ (R.slab.setting.e μ) f (R.F (sign b * z.1.val,z.2)) := by
      change mvfderiv A₄ f _ ((R.exportSetting b).e μ _) = _
      rw [R.exportSetting_frame b μ]
      exact (mvfderiv A₄ f (R.F (sign b * z.1.val,z.2))).map_smul (frameSign b μ) _
    exact hs.trans ((congrArg (frameSign b μ * ·) k).trans (mul_assoc _ _ _).symm)
  connection μ z α β := by
    have hp : firstPoint P.leaf (clockTime b) z = P.point (sign b * z.1.val,z.2) :=
      (P.point_leaf (clockTime b z.1) z.2).symm
    refine (connection_sign (R.exportSetting_frame b) μ _ α β).trans ?_
    rw [hp,← h.forward_connection μ (mem_time b z)]
    rfl

/-- The entries of the exported potential `Q B_l Q`. -/
theorem potential_sign (h : Member R P B₀) (b : Bool) (l : Fin 3) (z : domain b × X)
    (α β : Fin 4) : (R.exported b).potential.B l (secondPoint (signedLeaf R b) z) α β =
      frameSign b α * frameSign b β * B₀.B l (firstPoint P.leaf (clockTime b) z) α β := by
  have hp : firstPoint P.leaf (clockTime b) z = P.point (sign b * z.1.val,z.2) :=
    (P.point_leaf (clockTime b z.1) z.2).symm
  rw [hp,h.potential _ (mem_time b z)]
  exact signedPotential_entry b R.forwardPotential l _ α β

/-- The leaves of the export have the metric of the member at the time `qτ` in the original labels,
for every parametrization of the leaves of the export. -/
theorem sameLeaves (h : Member R P B₀) (b : Bool) {L : (domain b).toInterval → Type*}
    [∀ s, TopologicalSpace (L s)] [∀ s, ChartedSpace X (L s)] [∀ s, IsManifold S₃ ∞ (L s)]
    [∀ s, MeasurableSpace (L s)] [∀ s, BorelSpace (L s)] [∀ s, SecondCountableTopology (L s)]
    {j : ∀ s, L s → R.M} (k : FramedSlab (R.exportSetting b) (domain b).toInterval L j) :
    SameLeaves P.slab k (clockTime b) (signedLeaf R b) where
  level := signed_level R b
  metric τ := by
    funext x
    have hg := h.product.g (mem_time b (τ,x))
    change inducedField S₃ I₀ (fun y => P.point (sign b * τ.val,y)) g₀ x =
      inducedField S₃ A₄ (fun y => R.F (sign b * τ.val,y)) R.g x at hg
    have hp : (fun y => P.point (sign b * τ.val,y)) = P.leaf (clockTime b τ) :=
      funext (P.point_leaf (clockTime b τ))
    rw [hp] at hg
    exact hg
  time := clock_preserving b

end Member

end Curvature.LowReference.ExportTransfer
