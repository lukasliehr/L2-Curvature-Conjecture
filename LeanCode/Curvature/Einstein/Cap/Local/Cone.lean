import Curvature.Einstein.Cap.Normal.Basic
import Curvature.Einstein.Cap.Match
import Curvature.Registration.GaugeUniqueness
import Curvature.Geometry.HalfSpaceInverse

/-!
# A comparison chart preserving the past half-space

Step 2 of `st:einstein-b:cap-matching:same-side`. Compactness of the
spatial unit sphere over the cap gives one speed. After applying the
harmonic comparison, keep a neighbourhood where the comparison chart
preserves the sign of the time coordinate and its entire past part
is contained in the comparison cone.
-/

open Filter Module Set Metric IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cap

open Sobolev (axis)
open Registration (IsometryOn)
open Registration
local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)


namespace Local

open Registration.Gauge

variable {g h : Field} {O : Set X} {r : ℝ}

private theorem split_metric {x : X} (ht : (g x).val 0 0 = -1)
    (hc : ∀ i : Fin 3, (g x).val 0 i.succ = 0) (v : X) :
    metric g x v v = -(v 0)^2 + RicciCoordinates.form (spatial (g x).val)
      (spacePart v) (spacePart v) := by
  have hh (i : Fin 3) : (g x).val i.succ 0 = 0 :=
    ((Einstein.symm (g x)).apply 0 i.succ).trans (hc i)
  rw [metric,RicciCoordinates.field,RicciCoordinates.form_apply,
    RicciCoordinates.form_apply,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ,ht,hc,hh,zero_mul,Finset.sum_const_zero,zero_add,add_zero,
    neg_one_mul,sq]
  rfl

theorem cap_speed (hr : 0 < r) (hs : ContDiffOn ℝ ∞ g (cap 0 r))
    (ht : ∀ x ∈ cap 0 r, (g x).val 0 0 = -1)
    (hc : ∀ x ∈ cap 0 r, ∀ i : Fin 3, (g x).val 0 i.succ = 0)
    (hp : ∀ x ∈ cap 0 r, (spatial (g x).val).PosDef) :
    ∃ C : ℝ, 0 < C ∧ Speed g 0 r C := by
  let Q (z : X × Space) := metric g z.1 (point 0 z.2) (point 0 z.2)
  let K := cap 0 r ×ˢ sphere (0 : Space) 1
  have hk : IsCompact K := (cap_compact 0 r).prod (isCompact_sphere _ _)
  have hn : K.Nonempty :=
    ⟨(point 0 0,axis 0),cap_point.mpr (mem_closedBall_self hr.le),by simp [axis]⟩
  have hv : Continuous (fun z : X × Space => point 0 z.2) :=
    spacetime.continuous.comp (continuous_const.prodMk continuous_snd)
  have ha : ContinuousOn Q K :=
    (((metric_smooth hs).continuousOn.comp continuous_fst.continuousOn
      (fun _ hz => hz.1)).clm_apply hv.continuousOn).clm_apply hv.continuousOn
  obtain ⟨z,hz,hmin⟩ := hk.exists_isMinOn hn ha
  have he (x : X) (hx : x ∈ cap 0 r) (w : Space) :
      Q (x,w) = RicciCoordinates.form (spatial (g x).val) w w := by
    change metric g x (point 0 w) (point 0 w) = _
    rw [split_metric (ht x hx) (hc x hx),point_time,spacePart_point]
    simp
  have hm : 0 < Q z := by
    have hu : z.2.ofLp ≠ 0 := fun h =>
      ne_zero_of_mem_unit_sphere ⟨z.2,hz.2⟩ (WithLp.ofLp_injective 2 h)
    have hq := (hp _ hz.1).dotProduct_mulVec_pos hu
    rw [star_trivial] at hq
    rw [show Q z = _ from he _ hz.1 z.2, RicciCoordinates.form_apply]
    simpa only [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_left_comm] using hq
  refine ⟨(Real.sqrt (Q z))⁻¹,by positivity,?_⟩
  intro x hx v hca
  let w := spacePart v
  have hbound : Q z * ‖w‖ ^ 2 ≤ RicciCoordinates.form (spatial (g x).val) w w := by
    by_cases hw : w = 0
    · simp [hw]
    have hn' : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hh : Q z ≤ Q (x,‖w‖⁻¹ • w) := hmin (show (x,‖w‖⁻¹ • w) ∈ K from
      ⟨hx,by simp [norm_smul,hn'.ne']⟩)
    rw [he _ hx,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at hh
    field_simp at hh
    nlinarith
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hm)]
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [mul_pow,Real.sq_sqrt hm.le,sq_abs]
  rw [split_metric (ht _ hx) (hc _ hx)] at hca
  exact hbound.trans (by linarith)

/-- A local gauge comparison with the correct side selected at the
origin. Later charts need only these sign and pullback properties. -/
structure Comparison (O : Set X) (g h : Field) (H : Gauge.Map) : Prop where
  center : (0 : X) ∈ H.source
  source : H.source ⊆ O
  target : H.target ⊆ O
  smooth : ContDiffOn ℝ ∞ H H.source
  inverse : ContDiffOn ℝ ∞ H.symm H.target
  side : ∀ x ∈ H.source, H x 0 ≤ 0 ↔ x 0 ≤ 0
  strict : ∀ x ∈ H.source, H x 0 < 0 ↔ x 0 < 0
  fixes : ∀ x ∈ H.source, x 0 = 0 → H x = x
  differential : ∀ x ∈ H.source, x 0 = 0 → fderiv ℝ H x = ContinuousLinearMap.id ℝ X
  pull : ∀ x ∈ H.source, x 0 ≤ 0 → ∀ u v,
    metric g x u v = metric h (H x) (fderiv ℝ H x u) (fderiv ℝ H x v)

theorem comparison (hr : 0 < r) (hg : Datum O 0 r g) (hh : Datum O 0 r h)
    (hv : EqOn g h (cap 0 r)) (hj : EqOn (jet g) (jet h) (cap 0 r))
    (ht : ∀ x ∈ cap 0 r, (g x).val 0 0 = -1)
    (hc : ∀ x ∈ cap 0 r, ∀ i : Fin 3, (g x).val 0 i.succ = 0) :
    ∃ H, Comparison O g h H := by
  obtain ⟨C,hC,hv'⟩ := cap_speed hr (hg.smooth.mono hg.contains) ht hc hg.space
  obtain ⟨H,δ,h⟩ := Registration.gauge_uniqueness hr hC
    (show C < 2*C by linarith) hg hh hv hj hv'
  have ht' : Continuous (fun x : X => x 0) := (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).continuous
  have hs : Continuous spacePart := spacetime.symm.continuous.snd
  let W := H.source ∩ {x : X | -δ < x 0} ∩ {x : X | ‖spacePart x‖ < r-2*C*(-x 0)}
  have hw : IsOpen W := (H.open_source.inter (isOpen_lt continuous_const ht')).inter
    (isOpen_lt hs.norm (continuous_const.sub (continuous_const.mul ht'.neg)))
  have hz : (0:X) ∈ cap 0 r := by
    exact ⟨rfl,show ‖(0:Space)‖ ≤ r by simpa using hr.le⟩
  have hc' : (0:X) ∈ W := by
    refine ⟨⟨h.contains hz,?_⟩,?_⟩
    · exact neg_neg_of_pos h.positive
    · have h₀ : spacePart 0 = 0 := rfl
      simpa only [mem_setOf_eq,h₀,PiLp.zero_apply,neg_zero,mul_zero,sub_zero,norm_zero] using hr
  have hcone (x : X) (hx : x ∈ W) (hs : x 0 ≤ 0) : x ∈ cone 0 r (2*C) δ := by
    simpa only [cone,mem_setOf_eq,zero_sub] using And.intro hx.1.2 (And.intro hs hx.2)
  have hcap (x : X) (hx : x ∈ W) (hs : x 0 = 0) : x ∈ cap 0 r :=
    ⟨hs,(by simpa only [mem_setOf_eq,hs,neg_zero,mul_zero,sub_zero] using hx.2 : ‖spacePart x‖ < r).le⟩
  let τ : X →L[ℝ] ℝ := -(EuclideanSpace.proj 0)
  have hτ (x : X) : τ x = -x 0 := rfl
  have hn : τ (-axis 0) = 1 := by simp [hτ,axis]
  obtain ⟨V,hV,h₀,hi,he⟩ := halfSpace_sign hn (p := 0) (map_zero τ) hw hc'
    (h.smooth.mono fun _ hx => hx.1.1) (fun x hx he => by
      have hf : x 0 = 0 := neg_eq_zero.mp he
      rw [h.fixes _ (hcap x hx hf)]
      exact he)
    (by rw [h.differential _ hz,ContinuousLinearMap.id_apply,hn]; exact zero_lt_one)
  have hside (x : X) (hx : x ∈ V) : H x 0 ≤ 0 ↔ x 0 ≤ 0 := by
    simpa only [hτ,neg_nonneg] using he x hx
  refine ⟨H.restrOpen V hV,⟨h.contains hz,h₀⟩,fun _ hx => h.source hx.1,
    fun _ hy => h.target hy.1,h.smooth.mono inter_subset_left,h.inverse.mono inter_subset_left,
    fun x hx => hside x hx.2,?_,fun _ hx he => h.fixes _ (hcap _ (hi hx.2) he),
    fun _ hx he => h.differential _ (hcap _ (hi hx.2) he),
    fun x hx hs => h.pullback x (hcone x (hi hx.2) hs)⟩
  intro x hx
  change H x 0 < 0 ↔ x 0 < 0
  refine ⟨fun hlt => ((hside x hx.2).mp hlt.le).lt_of_ne (fun heq => ?_),
    fun hlt => h.past x (hcone x (hi hx.2) hlt.le) hlt⟩
  rw [h.fixes _ (hcap x (hi hx.2) heq),heq] at hlt
  exact lt_irrefl _ hlt

variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}
    {A : Face N M ε} {B : Face N P ε} {p : N}


theorem normal_datum (a : Normal A p) (ho : IsOpen O) (ho' : O ⊆ a.Z.source)
    (hs : cap 0 r ⊆ O) : Datum O 0 r a.G where
  openSet := ho
  contains := hs
  smooth := a.G_smooth.mono ho'
  units := a.regular.mono_left ho'
  vacuum x hx := a.vacuum x (ho' hx)
  time _ hx := (a.time _ (ho' (hs hx)) hx.1).trans_lt neg_one_lt_zero
  space _ hx := a.space _ (ho' (hs hx)) hx.1

theorem normal_comparison (h : Compatible A B) (a : Normal A p) (b : Normal B p) :
    ∃ H, Comparison (a.Z.source ∩ b.Z.source) a.G b.G H := by
  let W := a.Z.source ∩ b.Z.source
  have hw : IsOpen W := a.Z.open_source.inter b.Z.open_source
  have hz : (0 : X) ∈ W := ⟨a.zero,b.zero⟩
  have ht : Continuous (point 0) := spacetime.continuous.comp (continuous_const.prodMk continuous_id)
  have hz' : point 0 0 ∈ W := by rw [show point 0 0 = 0 from spacetime.map_zero]; exact hz
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ht.continuousAt (x := 0) |>.preimage_mem_nhds (hw.mem_nhds hz'))
  have hs : cap 0 r ⊆ W := by rw [cap_image]; exact image_subset_iff.mpr hsub
  have he (x) (hx : x ∈ cap 0 r) := h.firstJet a b (hs hx).1 (hs hx).2 hx.1
  exact comparison hr (normal_datum a hw inter_subset_left hs)
    (normal_datum b hw inter_subset_right hs)
    (fun x hx => (he x hx).1) (fun x hx => (he x hx).2)
    (fun x hx => a.time x (hs hx).1 hx.1) (fun x hx => a.cross x (hs hx).1 hx.1)

end Local
end Curvature.Einstein.Cap
