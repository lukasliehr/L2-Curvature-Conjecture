import Curvature.Optical.ClosedData.Basic
import Curvature.Optical.NormalizedPhase.CutCharts.Coordinates
import Curvature.Optical.NormalizedPhase.Manifold.Family

/-!
# The hypersurface of a fixed value of the phase

For Lemma `st:fd119-1:cut-charts`. The map `(t,y) ↦ (t,Φ_t⁻¹(z,y))` over a closed subinterval
J parametrizes the points over J with `U = z`. It is smooth up to the caps and has the
continuous left inverse given by the time and the covector labels. Its derivative is
`(σ,w) ↦ σnL + (0,DΦ_t⁻¹(0,w))`.
-/

open Filter Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space)
open NormalData (Event Family Ψ)
open Heat.Plane (X)
open Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Interval.model
local notation "𝓔" => 𝓘(ℝ,Event)
local notation "𝓑" => 𝓘(ℝ,ℝ × X)

variable {θ : Sphere} {τ m : ℝ} {I : Set ℝ} (P : Product τ m I) {U : Family}
    (Θ : ℝ × PhaseSpace θ → Space) (a : AngularBasis θ) (z : ℝ) {r s : ℝ}

open Classical in
/-- The point of the interval with coordinate t, for t in the interval. -/
def Product.point (t : ℝ) : P.domain :=
  if h : t ∈ I then ⟨t,h⟩ else ⟨0,Prefix.zero_mem P.time.1 P.interval⟩

theorem Product.point_val {t : ℝ} (ht : t ∈ I) : (P.point t).val = t := by
  rw [Product.point,dif_pos ht]

/-- The map `(t,y) ↦ (t,Φ_t⁻¹(z,y))`. -/
def Product.sheet (p : ℝ × X) : P.domain × Space := (P.point p.1,cut Θ a (p.1,(z,p.2)))

/-- The same map in the coordinates of the slab. -/
def sheetIn (p : ℝ × X) : Event := (p.1,cut Θ a (p.1,(z,p.2)))

/-- The parameters over a closed time interval. -/
abbrev strip (r s : ℝ) : Set (ℝ × X) := ClosedData.cylinder r s X

variable {P Θ a z}

theorem incl_sheet {p : ℝ × X} (hp : p.1 ∈ I) : incl (P.sheet Θ a z p) = sheetIn Θ a z p :=
  Prod.ext (P.point_val hp) rfl

theorem clock_sheet {p : ℝ × X} (hp : p.1 ∈ I) : P.clock (P.sheet Θ a z p) = p.1 :=
  P.point_val hp

variable (hJ : Icc r s ⊆ I) (hΘ : SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) Θ)
include hJ hΘ

theorem sheetIn_smooth : ContDiffOn ℝ ∞ (sheetIn Θ a z) (strip r s) := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × X => (p.1,(z,p.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  exact contDiffOn_fst.prodMk ((cut_smooth a hΘ).smooth.comp hc.contDiffOn
    fun p hp => ⟨hJ hp.1,mem_univ _⟩)

omit hΘ in
theorem incl_sheet_on : EqOn (incl ∘ P.sheet Θ a z) (sheetIn Θ a z) (strip r s) :=
  fun _ hp => incl_sheet (hJ hp.1)

/-- The parametrization is smooth, also at the caps. -/
theorem sheet_smooth : ContMDiffOn 𝓑 A ∞ (P.sheet Θ a z) (strip r s) := fun p hp =>
  smooth_into (((sheetIn_smooth hJ hΘ).contMDiffOn p hp).congr (incl_sheet_on hJ)
    (incl_sheet_on hJ hp))

/-- The parametrization has local open extensions in the charts, also at the caps. -/
theorem sheet_extension {p : ℝ × X} (hp : p ∈ strip r s) {b : P.domain × Space}
    (hb : P.sheet Θ a z p ∈ (extChartAt A b).source) :
    Coarea.ExtendsAt ∞ (strip r s) p (extChartAt A b ∘ P.sheet Θ a z) := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × X => (p.1,(z,p.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  obtain ⟨W,f,ho,hw,hf,he⟩ :=
    ((cut_smooth a hΘ) (p.1,(z,p.2)) ⟨hJ hp.1,mem_univ _⟩).open_extension
  refine chart_extension hp ⟨fun y => (y.1,f (y.1,(z,y.2))),(fun y => (y.1,(z,y.2))) ⁻¹' W,
    ho.preimage hc.continuous,hw,contDiff_fst.contDiffOn.prodMk
      (hf.comp hc.contDiffOn fun _ h => h),fun y hy => ?_⟩ hb
  rw [incl_sheet_on hJ hy.1]
  exact Prod.ext rfl (he ⟨⟨hJ hy.1.1,mem_univ _⟩,hy.2⟩)

omit hJ in
theorem sheet_value {p : ℝ × X} (hp : p.1 ∈ I) : P.lift U (P.sheet Θ a z p,θ) = z := by
  change U ((P.point p.1).val,cut Θ a (p.1,(z,p.2)),θ) = z
  rw [P.point_val hp]
  exact cut_value a hΘ hp (z,p.2)

/-- The image consists of the points over J at which the phase has the given value. -/
theorem sheet_image : P.sheet Θ a z '' strip r s =
    {q | P.clock q ∈ Icc r s ∧ P.lift U (q,θ) = z} := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(clock_sheet (hJ hp.1)).symm ▸ hp.1,sheet_value hΘ (hJ hp.1)⟩
  · rintro ⟨hq,hz⟩
    have ht : q.1.val ∈ I := q.1.property
    have hv : ((label a).symm (Ψ U q.1.val θ q.2)).1 = z := by
      rw [← label_fst a,(label a).apply_symm_apply]
      exact hz
    refine ⟨(q.1.val,((label a).symm (Ψ U q.1.val θ q.2)).2),⟨hq,mem_univ _⟩,
      Prod.ext (Subtype.ext (P.point_val ht)) ?_⟩
    change cut Θ a (q.1.val,(z,((label a).symm (Ψ U q.1.val θ q.2)).2)) = q.2
    rw [← hv]
    exact cut_labels a hΘ ht q.2

/-- The parametrization is an embedding, with inverse given by the time and the labels. -/
theorem sheet_embedding (h : Phase P U) (hrs : r ≤ s) :
    Topology.IsEmbedding ((strip r s).restrict (P.sheet Θ a z)) := by
  have hs : Continuous fun q : P.domain × Space => Ψ U q.1.val θ q.2 :=
    (h.smooth_map θ).smooth.continuousOn.comp_continuous incl_continuous incl_mem
  let f (q : P.domain × Space) : strip r s :=
    ⟨((projIcc r s hrs q.1.val).val,((label a).symm (Ψ U q.1.val θ q.2)).2),
      (projIcc r s hrs q.1.val).property,mem_univ _⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_subtype_val.comp
        (continuous_projIcc.comp (continuous_subtype_val.comp continuous_fst))
    · exact continuous_snd.comp ((label a).symm.continuous.comp hs)
  refine Function.LeftInverse.isEmbedding (f := f) ?_ hf
    (sheet_smooth hJ hΘ).continuousOn.restrict
  rintro ⟨p,hp⟩
  have ht : p.1 ∈ I := hJ hp.1
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change (projIcc r s hrs (P.point p.1).val).val = p.1
    rw [P.point_val ht,projIcc_of_mem hrs hp.1]
  · change ((label a).symm (Ψ U (P.point p.1).val θ (cut Θ a (p.1,(z,p.2))))).2 = p.2
    rw [P.point_val ht,labels_cut a hΘ ht]

section Derivative

variable {p : ℝ × X} (hp : p ∈ strip r s) (hrs : r < s)
include hp hrs

omit hJ hΘ in
theorem slice_curve : UniqueDiffWithinAt ℝ (Icc r s) p.1 := uniqueDiffOn_Icc hrs p.1 hp.1

/-- The derivative within the closed strip. -/
theorem sheetIn_deriv (h : Phase P U) (σ : ℝ) (w : X) :
    fderivWithin ℝ (sheetIn Θ a z) (strip r s) p (σ,w) =
      (σ,σ • P.velocity U θ (sheetIn Θ a z p) +
        fderiv ℝ (fun y => cut Θ a (p.1,y)) (z,p.2) (0,w)) := by
  have ht : p.1 ∈ I := hJ hp.1
  have hd := ((sheetIn_smooth (a := a) (z := z) hJ hΘ).differentiableOn (by simp)
    p hp).hasFDerivWithinAt
  set D := fderivWithin ℝ (sheetIn Θ a z) (strip r s) p
  have h1 : D (1,0) = (1,P.velocity U θ (sheetIn Θ a z p)) := by
    have hk : HasDerivWithinAt (fun σ => ((σ,p.2) : ℝ × X)) (1,0) (Icc r s) p.1 :=
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
    have hc := hd.comp_hasDerivWithinAt (f := fun σ => ((σ,p.2) : ℝ × X)) p.1 hk
      fun σ hσ => ⟨hσ,mem_univ _⟩
    have hv := ((hasDerivAt_id p.1).hasDerivWithinAt (s := Icc r s)).prodMk
      ((cut_velocity a hΘ h ht (z,p.2)).mono hJ)
    exact (slice_curve hp hrs).eq_deriv _ hc hv
  have h2 : D (0,w) = (0,fderiv ℝ (fun y => cut Θ a (p.1,y)) (z,p.2) (0,w)) := by
    have hk : HasFDerivWithinAt (fun y : X => ((p.1,y) : ℝ × X)) (.inr ℝ ℝ X) univ p.2 :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).hasFDerivWithinAt
    have hc := (hd.comp (f := fun y : X => ((p.1,y) : ℝ × X)) (s := univ) p.2 hk
      fun y _ => ⟨hp.1,mem_univ _⟩).hasFDerivAt univ_mem
    have he := (((cut_smooth a hΘ).spatial ht).differentiable (by simp) (z,p.2)).hasFDerivAt.comp
      p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z p.2)
    exact DFunLike.congr_fun (hc.unique ((hasFDerivAt_const p.1 p.2).prodMk he)) w
  rw [show ((σ,w) : ℝ × X) = σ • ((1:ℝ),(0:X)) + (0,w) by simp,map_add,map_smul,h1,h2]
  ext1 <;> simp

/-- The derivative on the manifold, in the coordinates of the slab. -/
theorem sheet_deriv (v : ℝ × X) :
    dι (P.sheet Θ a z p) (mfderivWithin 𝓑 A (P.sheet Θ a z) (strip r s) p v) =
      fderivWithin ℝ (sheetIn Θ a z) (strip r s) p v := by
  have hu : UniqueMDiffWithinAt 𝓑 (strip r s) p :=
    (ClosedData.unique hrs p hp).uniqueMDiffWithinAt
  have hm := (sheet_smooth (P := P) (a := a) (z := z) hJ hΘ p hp).mdifferentiableWithinAt (by simp)
  have hc := mfderivWithin_comp p
    ((incl_mdifferentiable (P.sheet Θ a z p)).mdifferentiableAt.mdifferentiableWithinAt (s := univ))
    hm (fun _ _ => mem_univ _) hu
  rw [mfderivWithin_univ,mfderivWithin_congr (incl_sheet_on hJ) (incl_sheet_on hJ hp),
    mfderivWithin_eq_fderivWithin] at hc
  exact (DFunLike.congr_fun hc v).symm

end Derivative

end Curvature.Optical.NormalizedPhase
