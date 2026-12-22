import Curvature.Measure.ProductDivergence.Integral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Divergence in full product coordinates

Lemma `st:fm109-2:divergence-curvature`. The metric is an arbitrary smooth
positive one, on the plane or up to the faces of a product. The integral of
the divergence of a compactly supported field vanishes on the plane. On a
product it is the sum of the fluxes through the finite faces, with the
outward unit normals and the induced areas.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.ProductDivergence

open Chart (Form IsPositiveOn divergenceWithin metricVolume rootDet)
open Sobolev (axis)

/-! ## The weighted integral over a coordinate domain -/

section Domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℝ E)
    {D K : Set E} {h : E → Form E} {Y : E → E}

/-- The density times a component of the field. -/
def weighted (h : E → Form E) (Y : E → E) (i : ι) (z : E) : ℝ :=
  rootDet e (h z) * e.repr (Y z) i

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem weighted_smooth (hh : IsPositiveOn h D) (hY : ContDiffOn ℝ 1 Y D) (i : ι) :
    ContDiffOn ℝ 1 (weighted e h Y i) D :=
  ((hh.rootDet_smooth e).of_le (by simp)).mul
    ((e.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn hY)

theorem density_eq (hv : Convex ℝ D) (hD : IsClosed D) (hh : IsPositiveOn h D)
    (hY : ContDiffOn ℝ 1 Y D) :
    (fun z => divergenceWithin h D Y z * rootDet e (h z)) =ᵐ[volume.restrict D]
      fun z => ∑ i, fderivWithin ℝ (weighted e h Y i) D z (e i) := by
  have hf : ∀ᵐ z ∂volume.restrict D, z ∉ frontier D :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hv.addHaar_frontier volume))
  filter_upwards [ae_restrict_mem hD.measurableSet,hf] with z hz hn
  have hi : z ∈ interior D := by
    rw [frontier,hD.closure_eq] at hn
    exact by_contra fun h => hn ⟨hz,h⟩
  have hN := mem_interior_iff_mem_nhds.mp hi
  rw [hh.divergence_density e hi ((hY.contDiffAt hN).differentiableAt one_ne_zero)]
  exact Finset.sum_congr rfl fun i _ => by rw [fderivWithin_of_mem_nhds hN]; rfl

/-- Integrability and value in the metric volume, from the coordinate derivatives. -/
theorem integral_volume (hv : Convex ℝ D) (hD : IsClosed D) (hh : IsPositiveOn h D)
    (hY : ContDiffOn ℝ 1 Y D)
    (hi : ∀ i, IntegrableOn (fun z => fderivWithin ℝ (weighted e h Y i) D z (e i)) D) :
    Integrable (divergenceWithin h D Y) (metricVolume e h D) ∧
      ∫ z, divergenceWithin h D Y z ∂metricVolume e h D =
        ∑ i, ∫ z in D, fderivWithin ℝ (weighted e h Y i) D z (e i) := by
  have hw : AEMeasurable (fun z => ENNReal.ofReal (rootDet e (h z))) (volume.restrict D) :=
    ((hh.rootDet_smooth e).continuousOn.aemeasurable hD.measurableSet).ennreal_ofReal
  have ht : ∀ᵐ z ∂volume.restrict D, ENNReal.ofReal (rootDet e (h z)) < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun z => (ENNReal.ofReal (rootDet e (h z))).toReal • divergenceWithin h D Y z)
      =ᵐ[volume.restrict D] fun z => ∑ i, fderivWithin ℝ (weighted e h Y i) D z (e i) := by
    refine EventuallyEq.trans (.of_forall fun z => ?_) (density_eq e hv hD hh hY)
    dsimp only
    rw [ENNReal.toReal_ofReal (show 0 ≤ rootDet e (h z) from Real.sqrt_nonneg _),smul_eq_mul,
      mul_comm]
  constructor
  · rw [metricVolume,integrable_withDensity_iff_integrable_smul₀' hw ht]
    exact (integrable_finsetSum _ fun i _ => hi i).congr he.symm
  · rw [metricVolume,integral_withDensity_eq_integral_toReal_smul₀ hw ht,integral_congr_ae he,
      integral_finsetSum _ fun i _ => hi i]

end Domain

variable {d : ℕ} {K : Set (Base d)} {h : Base d → Form (Base d)} {Y : Base d → Base d} {a b : ℝ}

/-- **The plane.** The total divergence of a compactly supported field is zero. -/
theorem divergence_plane {h : Plane d → Form (Plane d)} {Y : Plane d → Plane d}
    (hh : IsPositiveOn h univ) (hY : ContDiff ℝ 1 Y) (hc : HasCompactSupport Y) :
    Integrable (divergenceWithin h univ Y) (metricVolume (planar d) h univ) ∧
      ∫ x, divergenceWithin h univ Y x ∂metricVolume (planar d) h univ = 0 := by
  have hz (i) := compact_partial_open isOpen_univ hc.isCompact (subset_univ _)
    (weighted_smooth (planar d) hh hY.contDiffOn i) (fun x hx => by
      rw [weighted,image_eq_zero_of_notMem_tsupport hx.2]
      simp) (show ‖planar d i‖ = 1 by simp [planar_apply,axis])
  have h₁ := integral_volume (planar d) convex_univ isClosed_univ hh hY.contDiffOn
    fun i => by simpa only [fderivWithin_univ] using (hz i).1
  refine ⟨h₁.1,h₁.2.trans (Finset.sum_eq_zero fun i _ => ?_)⟩
  simpa only [fderivWithin_univ] using (hz i).2

/-- The area measure induced on the slice at height `c`. -/
def faceArea (h : Base d → Form (Base d)) (c : ℝ) : Measure (Plane d) :=
  volume.withDensity fun y => ENNReal.ofReal (rootDet (planar d) (induced (h (c,y))))

/-- The flux through a face, in the direction of the given normal field. -/
def flux (h : Base d → Form (Base d)) (Y : Base d → Base d) (c : ℝ) (ν : Plane d → Base d) : ℝ :=
  ∫ y, h (c,y) (Y (c,y)) (ν y) ∂faceArea h c

/-- Outward unit normals at an upper face. -/
def UpperNormal (h : Base d → Form (Base d)) (c : ℝ) (ν : Plane d → Base d) : Prop :=
  ∀ y, IsUnitNormal (h (c,y)) (ν y) ∧ 0 < (ν y).1

/-- Outward unit normals at a lower face. -/
def LowerNormal (h : Base d → Form (Base d)) (c : ℝ) (ν : Plane d → Base d) : Prop :=
  ∀ y, IsUnitNormal (h (c,y)) (ν y) ∧ (ν y).1 < 0

section Faces

variable {B : Set ℝ} {c : ℝ} (hh : IsPositiveOn h (domain d B)) (hc : c ∈ B)
include hh hc

theorem induced_positive : IsPositiveOn (fun y => induced (h (c,y))) univ := by
  refine ⟨?_,fun y _ v w => hh.symm (c,y) ⟨hc,mem_univ _⟩ _ _,fun y _ v hv =>
    hh.positive (c,y) ⟨hc,mem_univ _⟩ (0,v) fun h₀ => hv (congrArg Prod.snd h₀)⟩
  have hs : ContDiffOn ℝ ∞ (fun y : Plane d => h (c,y)) univ :=
    hh.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ => ⟨hc,mem_univ _⟩
  refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => ?_
  exact (hs.clm_apply contDiffOn_const).clm_apply contDiffOn_const

theorem flux_integral (Y : Base d → Base d) (ν : Plane d → Base d) :
    flux h Y c ν = ∫ y, h (c,y) (Y (c,y)) (ν y) *
      rootDet (planar d) (induced (h (c,y))) := by
  have hs := contDiffOn_univ.mp ((induced_positive hh hc).rootDet_smooth (planar d))
  rw [flux,faceArea,integral_withDensity_eq_integral_toReal_smul₀
    hs.continuous.measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (show 0 ≤ rootDet (planar d) (induced (h (c,y))) from
    Real.sqrt_nonneg _),smul_eq_mul,mul_comm]

theorem flux_upper {ν : Plane d → Base d} (hν : UpperNormal h c ν) (Y : Base d → Base d) :
    flux h Y c ν = ∫ y, weighted (full d) h Y 0 (c,y) := by
  rw [flux_integral hh hc]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [(hν y).1.flux_upper (hh.symm (c,y) ⟨hc,mem_univ _⟩) (hν y).2,weighted,full_repr,mul_comm]
  rfl

theorem flux_lower {ν : Plane d → Base d} (hν : LowerNormal h c ν) (Y : Base d → Base d) :
    flux h Y c ν = -∫ y, weighted (full d) h Y 0 (c,y) := by
  rw [flux_integral hh hc,← integral_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [(hν y).1.flux_lower (hh.symm (c,y) ⟨hc,mem_univ _⟩) (hν y).2,weighted,full_repr,mul_comm]
  rfl

/-- On each finite face the two outward normals exist and are unique. -/
theorem normals : UpperNormal h c (fun y => normal (h (c,y))) ∧
    LowerNormal h c (fun y => -normal (h (c,y))) ∧
    (∀ ν, UpperNormal h c ν → ν = fun y => normal (h (c,y))) ∧
    ∀ ν, LowerNormal h c ν → ν = fun y => -normal (h (c,y)) := by
  have hn := fun y : Plane d => normal_spec (hh.positive (c,y) ⟨hc,mem_univ _⟩)
  exact ⟨fun y => ⟨(hn y).1,(hn y).2.1⟩,fun y => ⟨(hn y).1.neg,neg_neg_of_pos (hn y).2.1⟩,
    fun ν hν => funext fun y => ((hn y).2.2 _ (hν y).1).1 (hν y).2,
    fun ν hν => funext fun y => ((hn y).2.2 _ (hν y).1).2 (hν y).2⟩

end Faces

section Product

variable {B : Set ℝ} (hc : IsClosed B) (hv : Convex ℝ B) (hu : UniqueDiffOn ℝ B)
    (hh : IsPositiveOn h (domain d B)) (hY : ContDiffOn ℝ 1 Y (domain d B)) (hK : IsCompact K)
    (hz : ∀ z ∈ domain d B, z ∉ K → Y z = 0)
include hc hu hh hY hK hz

theorem weighted_compact (i : Fin (d+1)) : Compact B K (weighted (full d) h Y i) :=
  ⟨hc,hu,hK,weighted_smooth _ hh hY i,fun z hm hk => by simp [weighted,hz z hm hk]⟩

theorem face_integrable {c : ℝ} (hm : c ∈ B) :
    Integrable (fun y : Plane d => weighted (full d) h Y 0 (c,y)) := by
  have hw := weighted_compact hc hu hh hY hK hz 0
  refine (contDiffOn_univ.mp (hw.smooth.comp (f := fun y : Plane d => (c,y))
    (contDiffOn_const.prodMk contDiffOn_id) fun _ _ => ⟨hm,mem_univ _⟩)).continuous
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (hK.image continuous_snd) fun y hy => ?_)
  exact by_contra fun hn => hy (hw.zero (c,y) ⟨hm,mem_univ _⟩ fun hk => hn ⟨(c,y),hk,rfl⟩)

include hv in
/-- Only the normal derivative survives the planar integration. -/
theorem divergence_product :
    Integrable (divergenceWithin h (domain d B) Y) (metricVolume (full d) h (domain d B)) ∧
      ∫ z, divergenceWithin h (domain d B) Y z ∂metricVolume (full d) h (domain d B) =
        ∫ y, ∫ w in B, fderivWithin ℝ (weighted (full d) h Y 0) (domain d B) (w,y) (1,0) := by
  haveI : (volume : Measure (Base d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hw := weighted_compact hc hu hh hY hK hz
  have h₁ := integral_volume (full d) (hv.prod convex_univ) (hc.prod isClosed_univ) hh hY
    fun i => (hw i).integrable _
  refine ⟨h₁.1,h₁.2.trans ?_⟩
  rw [Fin.sum_univ_succ,Finset.sum_eq_zero fun i _ => ?_,add_zero,full_zero,(hw 0).normal_first]
  rw [full_succ]
  exact (hw i.succ).tangential i

end Product

/-- **A compact product.** Both faces contribute their outward flux. -/
theorem divergence_interval (hab : a < b) (hh : IsPositiveOn h (domain d (Icc a b)))
    (hY : ContDiffOn ℝ 1 Y (domain d (Icc a b))) (hK : IsCompact K)
    (hz : ∀ z ∈ domain d (Icc a b), z ∉ K → Y z = 0) {ν μ : Plane d → Base d}
    (hν : UpperNormal h b ν) (hμ : LowerNormal h a μ) :
    Integrable (divergenceWithin h (domain d (Icc a b)) Y)
        (metricVolume (full d) h (domain d (Icc a b))) ∧
      ∫ z, divergenceWithin h (domain d (Icc a b)) Y z
        ∂metricVolume (full d) h (domain d (Icc a b)) = flux h Y b ν + flux h Y a μ := by
  have hu := uniqueDiffOn_Icc hab
  have hw := weighted_compact isClosed_Icc hu hh hY hK hz 0
  have h₁ := divergence_product isClosed_Icc (convex_Icc a b) hu hh hY hK hz
  refine ⟨h₁.1,h₁.2.trans ?_⟩
  have hb := right_mem_Icc.mpr hab.le
  have ha := left_mem_Icc.mpr hab.le
  simp only [line_interval hab hw]
  rw [integral_sub (face_integrable isClosed_Icc hu hh hY hK hz hb)
    (face_integrable isClosed_Icc hu hh hY hK hz ha),flux_upper hh hb hν,flux_lower hh ha hμ,
    sub_eq_add_neg]

/-- **A half-line.** The only finite face is the upper one. -/
theorem divergence_half (hh : IsPositiveOn h (domain d (Iic b)))
    (hY : ContDiffOn ℝ 1 Y (domain d (Iic b))) (hK : IsCompact K)
    (hz : ∀ z ∈ domain d (Iic b), z ∉ K → Y z = 0) {ν : Plane d → Base d}
    (hν : UpperNormal h b ν) :
    Integrable (divergenceWithin h (domain d (Iic b)) Y)
        (metricVolume (full d) h (domain d (Iic b))) ∧
      ∫ z, divergenceWithin h (domain d (Iic b)) Y z
        ∂metricVolume (full d) h (domain d (Iic b)) = flux h Y b ν := by
  have hu := uniqueDiffOn_Iic b
  have hw := weighted_compact isClosed_Iic hu hh hY hK hz 0
  have h₁ := divergence_product isClosed_Iic (convex_Iic b) hu hh hY hK hz
  refine ⟨h₁.1,h₁.2.trans ?_⟩
  simp only [line_half hw]
  exact (flux_upper hh (self_mem_Iic : b ∈ Iic b) hν Y).symm

end Curvature.ProductDivergence
