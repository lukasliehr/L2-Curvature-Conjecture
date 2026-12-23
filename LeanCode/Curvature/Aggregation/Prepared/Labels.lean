import Curvature.Aggregation.SignedPrefix.FaceFrame

/-!
# Norms, labels and quantifiers of the prepared fields

Definition `st:angular:choices`, the conventions for the four fields. The own `L^m` norm is a
supremum over the angles considered and all real levels. The rays of an angle carry the coordinate
measure `dv dy` and the measure `dv dA₀` in the transported labels `z = (v,y)`, which are comparable
by the density of the section area. Bounds for a single cap are required for every cap also if there
is no separated pair, and bounds for pairs in both orders. A cap system for cells of diameter `d₀`
is one for every larger diameter `d_in ≤ 1/4` with the same pairs.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical.AngularGeometry
open Spectral (Datum)
open TransportCap (Plane)

/-! ### Cells of a smaller diameter -/

/-- The cap constants with another upper bound for the diameters of the cells. -/
def CapConstants.withDiameter (κ : CapConstants) {d : ℝ} (hd : d ∈ Ioc (0:ℝ) (1/4)) :
    CapConstants := { κ with d₀ := d, d₀_mem := hd }

/-- A cap system is also a cap system for a larger diameter of the cells. -/
def CapSystem.enlargeCells {κ : CapConstants} {j : ℕ} (K : CapSystem κ j) {d : ℝ}
    (hd : d ∈ Ioc (0:ℝ) (1/4)) (h : κ.d₀ ≤ d) : CapSystem (κ.withDiameter hd) j where
  Γ := K.Γ
  η := K.η
  borel := K.borel
  mem := K.mem
  sum := K.sum
  support := K.support
  separated := K.separated
  Ω := K.Ω
  Ω_borel := K.Ω_borel
  Ω_disjoint := K.Ω_disjoint
  Ω_cover := K.Ω_cover
  Ω_diam k := (K.Ω_diam k).trans h

/-- The caps, their weights, the cells and the separated pairs are unchanged. -/
theorem CapSystem.enlargeCells_spec {κ : CapConstants} {j : ℕ} (K : CapSystem κ j) {d : ℝ}
    (hd : d ∈ Ioc (0:ℝ) (1/4)) (h : κ.d₀ ≤ d) : (κ.withDiameter hd).δ j = κ.δ j ∧
      (K.enlargeCells hd h).Γ = K.Γ ∧ (K.enlargeCells hd h).η = K.η ∧
      (K.enlargeCells hd h).Ω = K.Ω ∧ (∀ ν, (K.enlargeCells hd h).B ν = K.B ν) ∧
      (∀ Ω, (K.enlargeCells hd h).centres Ω = K.centres Ω) ∧
      ∀ Ω, (K.enlargeCells hd h).orderedPairs Ω = K.orderedPairs Ω := by
  classical
  refine ⟨rfl,rfl,rfl,rfl,fun _ => rfl,fun Ω => Finset.ext fun ν => ?_,fun Ω => Finset.ext ?_⟩
  · rw [CapSystem.mem_centres,CapSystem.mem_centres]
    rfl
  · rintro ⟨ν,ν'⟩
    rw [CapSystem.mem_orderedPairs,CapSystem.mem_orderedPairs,CapSystem.mem_centres,
      CapSystem.mem_centres,CapSystem.mem_centres,CapSystem.mem_centres]
    rfl

/-! ### Hermitian lengths -/

/-- The length of a complex tensor is the Hermitian square sum of its real and imaginary parts. -/
theorem size_hermitian {J : Time.Domain} (D : NormalSlab J Space Space) {x : ℝ × Space}
    (hx : x.1 ∈ J.carrier) {r : ℕ} (F : (ℝ × Space) [×r]→L[ℝ] ℂ) :
    Optical.PhaseSlab.size D x F ^ 2 =
      Optical.PhaseSlab.size D x (Complex.reCLM.compContinuousMultilinearMap F) ^ 2 +
        Optical.PhaseSlab.size D x (Complex.imCLM.compContinuousMultilinearMap F) ^ 2 := by
  have h := Optical.PhaseSlab.observerBasis_ortho D hx
  rw [Optical.PhaseSlab.size_sq D hx h,Optical.PhaseSlab.size_sq D hx h,
    Optical.PhaseSlab.size_sq D hx h,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,
    sq_abs,sq,sq]
  rfl

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-! ### Own norms -/

/-- The own `L^m` norm over the angles in `B`, the supremum over these angles and all levels of the
norms on the faces with `dt dA_t`. -/
def ownOver (B : Set Sphere) (m : ℝ≥0∞) (F : ℝ × Space → Sphere → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ θ ∈ B, X.opticalSlab.ownNorm m θ fun x => F x θ

theorem ownOver_le_iff {B : Set Sphere} {m M : ℝ≥0∞} {F : ℝ × Space → Sphere → ℝ≥0∞} :
    X.ownOver B m F ≤ M ↔
      ∀ θ ∈ B, ∀ v : ℝ, eLpNorm (fun x => F x θ) m (X.faceMeasure v θ) ≤ M := by
  simp only [ownOver,Optical.PhaseSlab.OpticalSlab.ownNorm,iSup_le_iff]
  rfl

/-- The norm `‖F‖_own` is the case of all angles with exponent two. -/
theorem ownNorm_eq (F : ℝ × Space → Sphere → ℝ≥0∞) : X.ownNorm F = X.ownOver univ 2 F := by
  simp only [ownNorm,ownOver,mem_univ,iSup_pos]

theorem ownOver_mono {B B' : Set Sphere} (h : B ⊆ B') (m : ℝ≥0∞)
    (F : ℝ × Space → Sphere → ℝ≥0∞) : X.ownOver B m F ≤ X.ownOver B' m F :=
  biSup_mono h

/-- A finite half norm of a cap value contains the membership in `L²(dA₀)` of its list in the leaf
frame. -/
theorem capHalf_mem {v : ℝ} {θ : Sphere} {r : ℕ} {F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (h : X.capHalf v θ F ≠ ⊤) :
    let P := sectionPlane (X.charts.chart θ).toSliceChart C.one_le_K (J := X.time) (t := 0)
      ⟨le_rfl,X.datum.pos.le⟩ v
    MemLp ((Optical.Bootstrap.Root.leaf P).list
      (sectionTensor (X.charts.chart θ).toSliceChart 0 v F)) 2
        (Optical.Bootstrap.Root.leaf P).P.μ := by
  intro P
  by_contra hm
  exact h (Optical.Planar.fractional_outside _ _ _ hm)

/-! ### Increments of screen tensors -/

/-- The length of the increment `F_ω - F_ν` of a field of the face input at one point. The field of
each angle is extended by zero on `T` and on the normal of this angle. -/
def fieldIncrement (F : CutField) (θ ν : Sphere) (x : ℝ × Space) : ℝ :=
  Optical.PhaseSlab.size X.datum.slab x (F.tensor X.phase θ x - F.tensor X.phase ν x)

/-- Each field is the pullback of itself by the projection on the screen of its angle, so it is its
own extension by zero. -/
theorem field_extension (F : CutField) {x : ℝ × Space} (hx : x.1 ∈ Icc 0 S) (θ : Sphere) :
    Optical.AngularGeometry.pull (X.phase.proj x θ) (F.tensor X.phase θ x) =
      F.tensor X.phase θ x :=
  (X.face_fields.1 F).screen x hx θ (mem_univ θ)

/-! ### Transported labels -/

/-- The measure `dv dA₀` in the transported labels `z = (v,y)` of an angle. -/
def labelArea (θ : Sphere) : Measure (ℝ × Plane) :=
  (volume : Measure (ℝ × Plane)).withDensity fun z =>
    ENNReal.ofReal ((X.charts.chart θ).areaDensity 0 z)

/-- The coordinate norm `L^q_z L^r_t` with `dv dy` along the rays of an angle. -/
def coordMixed {W : Type*} [ENorm W] (θ : Sphere) (q r : ℝ≥0∞) (H : ℝ × Space → W) : ℝ≥0∞ :=
  TransportCap.mixed (volume : Measure (ℝ × Plane)) (Icc 0 S) q r
    fun z => H ((X.charts.chart θ).point z)

/-- The norm `L^q_z L^r_t` with `dv dA₀` along the rays of an angle. -/
def areaMixed {W : Type*} [ENorm W] (θ : Sphere) (q r : ℝ≥0∞) (H : ℝ × Space → W) : ℝ≥0∞ :=
  TransportCap.mixed (X.labelArea θ) (Icc 0 S) q r fun z => H ((X.charts.chart θ).point z)

private theorem initial_mem : (0:ℝ) ∈ X.time.carrier := ⟨le_rfl,X.datum.pos.le⟩

theorem initialDensity_measurable (θ : Sphere) :
    Measurable fun z => ENNReal.ofReal ((X.charts.chart θ).areaDensity 0 z) :=
  ((X.charts.chart θ).areaDensity_continuous X.initial_mem).measurable.ennreal_ofReal

/-- The measure `dv dA₀` integrates the area of the initial sections and then the levels. -/
theorem lintegral_labelArea (θ : Sphere) {H : ℝ × Space → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H (z.1,(X.charts.chart θ).x 0 z) ∂X.labelArea θ =
      ∫⁻ v, ∫⁻ x, H (v,x) ∂X.area 0 v θ := by
  have h0 := X.initial_mem
  have hx : Continuous ((X.charts.chart θ).x 0) := ((X.charts.chart θ).smooth_x 0 h0).continuous
  have hd := X.initialDensity_measurable θ
  have hF : Measurable fun z : ℝ × Plane => H (z.1,(X.charts.chart θ).x 0 z) :=
    hH.comp (measurable_fst.prodMk hx.measurable)
  rw [labelArea,lintegral_withDensity_eq_lintegral_mul _ hd hF,
    Measure.volume_eq_prod,lintegral_prod _ (hd.mul hF).aemeasurable]
  refine lintegral_congr fun v => ?_
  have hs : Measurable fun y : Plane => (v,y) := measurable_const.prodMk measurable_id
  have hv : Measurable fun x : Space => H (v,x) :=
    hH.comp (measurable_const.prodMk measurable_id')
  have hy : Measurable fun y : Plane => (X.charts.chart θ).x 0 (v,y) := hx.measurable.comp hs
  have hd' : Measurable fun y : Plane =>
      ENNReal.ofReal ((X.charts.chart θ).areaDensity 0 (v,y)) := hd.comp hs
  rw [(X.area_density h0 v θ).1,lintegral_map hv hy]
  exact (lintegral_withDensity_eq_lintegral_mul _ hd' (hv.comp hy)).symm

/-- With the density bounds of the face input the outer measures satisfy
`K_f⁻¹ dv dy ≤ dv dA₀ ≤ K_f dv dy`. -/
theorem labelArea_comparable {Kf Raff : ℝ} (h : X.FaceInput Kf Raff) (θ : Sphere) :
    ENNReal.ofReal Kf⁻¹ • (volume : Measure (ℝ × Plane)) ≤ X.labelArea θ ∧
      X.labelArea θ ≤ ENNReal.ofReal Kf • (volume : Measure (ℝ × Plane)) := by
  have hb (z : ℝ × Plane) := (h.density X.initial_mem z.1 θ).2 z.2
  constructor
  · rw [← withDensity_const]
    exact withDensity_mono (.of_forall fun z => ENNReal.ofReal_le_ofReal (hb z).1)
  · rw [← withDensity_const]
    exact withDensity_mono (.of_forall fun z => ENNReal.ofReal_le_ofReal (hb z).2)

/-- The two mixed norms are comparable with the factor `K_f^{1/q}`, which is one for `q = ∞`. -/
theorem mixed_comparable {Kf Raff : ℝ} (h : X.FaceInput Kf Raff) {W : Type*} [ENorm W]
    (θ : Sphere) (q r : ℝ≥0∞) (H : ℝ × Space → W) :
    X.areaMixed θ q r H ≤ ENNReal.ofReal Kf ^ (1/q).toReal * X.coordMixed θ q r H ∧
      X.coordMixed θ q r H ≤ ENNReal.ofReal Kf ^ (1/q).toReal * X.areaMixed θ q r H := by
  obtain ⟨h1,h2⟩ := X.labelArea_comparable h θ
  have h0 := h.pos
  have hK : ENNReal.ofReal Kf ≠ 0 := (ENNReal.ofReal_pos.mpr h0).ne'
  have h3 : (volume : Measure (ℝ × Plane)) ≤ ENNReal.ofReal Kf • X.labelArea θ := by
    refine le_trans (le_of_eq ?_) (IsOrderedSMul.smul_le_smul_left _ _ h1 (ENNReal.ofReal Kf))
    rw [smul_smul,← ENNReal.ofReal_mul h0.le,mul_inv_cancel₀ h0.ne',ENNReal.ofReal_one,one_smul]
  constructor
  · refine (eLpNorm_mono_measure _ h2).trans_eq ?_
    rw [eLpNorm_smul_measure_of_ne_zero hK,smul_eq_mul]
    rfl
  · refine (eLpNorm_mono_measure _ h3).trans_eq ?_
    rw [eLpNorm_smul_measure_of_ne_zero hK,smul_eq_mul]
    rfl

/-! ### Quantifiers over caps and pairs -/

/-- A requirement `Q j r h ν` on single caps. It is imposed for every scale `Λ = 2^j`, every
exponent `r`, every datum with support in a cell of the annulus and every centre of the cell. -/
def EveryCap (Q : ℕ → ℕ → (Space → ℂ) → Sphere → Prop) : Prop :=
  ∀ (j r : ℕ) (k : Fin C.caps.K₀) (h : Space → ℂ),
    Datum ((X.system j).cell ((X.system j).Ω k)) h →
      ∀ ν ∈ (X.system j).centres ((X.system j).Ω k), Q j r h ν

/-- A requirement `Q j r h ν ν'` on pairs. It is imposed for the same data and for both orders of
every separated pair of each cell. -/
def EveryPair (Q : ℕ → ℕ → (Space → ℂ) → Sphere → Sphere → Prop) : Prop :=
  ∀ (j r : ℕ) (k : Fin C.caps.K₀) (h : Space → ℂ),
    Datum ((X.system j).cell ((X.system j).Ω k)) h →
      ∀ o ∈ (X.system j).orderedPairs ((X.system j).Ω k), Q j r h o.1 o.2

variable {X} {Q : ℕ → ℕ → (Space → ℂ) → Sphere → Sphere → Prop}

/-- The requirement for all pairs contains the one for the exchanged pairs. -/
theorem EveryPair.symm (H : X.EveryPair Q) : X.EveryPair fun j r h ν ν' => Q j r h ν' ν :=
  fun j r k h d o ho => H j r k h d (o.2,o.1) (CapSystem.orderedPairs_swap ho)

/-- In terms of unordered pairs both orders are required. -/
theorem everyPair_iff : X.EveryPair Q ↔ ∀ (j r : ℕ) (k : Fin C.caps.K₀) (h : Space → ℂ),
    Datum ((X.system j).cell ((X.system j).Ω k)) h → ∀ ν ν' : Sphere,
      s(ν,ν') ∈ (X.system j).separatedPairs ((X.system j).Ω k) → Q j r h ν ν' ∧ Q j r h ν' ν := by
  have he {j : ℕ} {Ω : Set Sphere} {ν ν' : Sphere} :
      s(ν,ν') ∈ (X.system j).separatedPairs Ω ↔ (ν,ν') ∈ (X.system j).orderedPairs Ω := by
    rw [CapSystem.mem_separatedPairs,CapSystem.mem_orderedPairs]
    exact Iff.rfl
  constructor
  · intro H j r k h d ν ν' hν
    have hν' := he.mp hν
    exact ⟨H j r k h d _ hν',H j r k h d _ (CapSystem.orderedPairs_swap hν')⟩
  · exact fun H j r k h d o ho => (H j r k h d o.1 o.2 (he.mpr ho)).1

/-- The bounds for single caps hold for both caps of every separated pair. -/
theorem EveryCap.pair {Q' : ℕ → ℕ → (Space → ℂ) → Sphere → Prop} (H : X.EveryCap Q') :
    X.EveryPair fun j r h ν ν' => Q' j r h ν ∧ Q' j r h ν' := fun j r k h d o ho => by
  obtain ⟨h1,h2,-⟩ := CapSystem.mem_orderedPairs.mp (show (o.1,o.2) ∈ _ from ho)
  exact ⟨H j r k h d _ h1,H j r k h d _ h2⟩

/-- Without separated pairs only the requirements for pairs are empty. -/
theorem everyPair_of_empty
    (H : ∀ j k, (X.system j).orderedPairs ((X.system j).Ω k) = ∅) : X.EveryPair Q :=
  fun j r k h _ o ho => by simp [H j k] at ho

end SignedPrefix
end Curvature.Aggregation
