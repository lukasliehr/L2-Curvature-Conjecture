import Curvature.Measure.Coarea.NullSetting.Expansion
import Curvature.Geometry.Optical

/-!
# Zero-shift products as temporal slabs

For st:coarea:null-setting, use the same open interval subtype and
horizontal tangent vectors as in the normal foliation. The construction
of a proper time domain requires a nonempty interval, while the pointwise
metric and gradient identities do not.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.ZeroShift
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} (a : Data (E := E) I M)

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

def clock (p : I × M) : ℝ := p.1.val

def domain (hi : (I : Set ℝ).Nonempty) : Time.Domain where
  carrier := I
  connected := a.interval
  proper := by
    obtain ⟨x,hx⟩ := hi
    obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (I.isOpen.mem_nhds hx)
    refine ⟨x,hx,x+r/2,hB ?_,by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

omit [IsManifold S ∞ M] [FiniteDimensional ℝ E] in
theorem smooth_clock : SmoothScalar A (clock (I := I) (M := M)) := by
  intro p b hp
  exact ⟨Prod.fst,univ,isOpen_univ,mem_univ _,contDiff_fst.contDiffOn,fun _ _ _ => rfl⟩

omit [FiniteDimensional ℝ E] in
theorem clock_deriv (p : I × M) (v : TangentSpace A p) :
    mvfderiv A clock p v = (v : ℝ × E).1 := by
  let L := ContinuousLinearMap.fst ℝ ℝ E
  have H : ScalarRepresentative A clock p p L univ :=
    ⟨isOpen_univ,mem_univ _,L.contDiff.contDiffOn,fun _ _ _ => rfl⟩
  rw [H.deriv (mem_extChartAt_source p) (mem_univ _), L.fderiv, chartD, mfderiv_extChartAt_self]
  rfl

theorem clock_gradient (p : I × M) :
    gradient A a.metric clock p = -(a.lapseValue p)⁻¹ • a.T p := by
  symm
  apply a.smooth.gradient_unique
  intro v
  let w : TangentSpace S p.2 := (v : ℝ × E).2
  let y : TangentSpace A p := (0,w)
  have he : v = (v : ℝ × E).1 • Data.timeField E p + y :=
    NormalFoliation.split (v : ℝ × E)
  have hz : a.metric p (a.T p) y = 0 := by
    have H := a.orthogonal p.1 p.2 w
    rw [leaf_deriv] at H
    exact H
  rw [clock_deriv, map_smul, smul_apply, smul_eq_mul]
  nth_rw 1 [he]
  rw [map_add, map_smul, a.normal_time, hz, add_zero, smul_eq_mul]
  have h := a.lapse_pos p
  field_simp

theorem clock_square (p : I × M) :
    clockSquare A a.metric clock p = -((a.lapseValue p)⁻¹)^2 := by
  rw [clockSquare, a.smooth.gradient_pairing, clock_gradient, map_smul, smul_eq_mul,
    Data.T, map_smul, smul_eq_mul, clock_deriv]
  change -(a.lapseValue p)⁻¹ * ((a.lapseValue p)⁻¹ * 1) = _
  ring

theorem lapse_eq (p : I × M) : lapse A a.metric clock p = a.lapseValue p := by
  rw [lapse,clock_square,neg_neg,Real.sqrt_sq (inv_pos.mpr (a.lapse_pos p)).le,inv_inv]

theorem normal_eq (p : I × M) : Curvature.normal A a.metric clock p = a.T p := by
  rw [Curvature.normal,lapse_eq,clock_gradient,smul_smul,neg_mul_neg,
    mul_inv_cancel₀ (a.lapse_pos p).ne',one_smul]

theorem slab (hi : (I : Set ℝ).Nonempty) (hd : finrank ℝ E = 3) :
    TemporalSlab (V := E) A a.metric (domain a hi) clock (fun _ => M)
      (fun r x => (r,x)) where
  dimension := by rw [finrank_prod, finrank_self, hd]
  spatial := hd
  metric := a.lorentzian
  clock := (scalar_contMDiff smooth_clock).of_le (by simp)
  timelike p := (clock_square a p).trans_lt (neg_neg_of_pos (sq_pos_of_pos
    (inv_pos.mpr (a.lapse_pos p))))
  values p := p.1.property
  interior p := by
    change (A).IsInteriorPoint p ↔ clock p ∈ interior (I : Set ℝ)
    rw [I.isOpen.interior_eq]
    exact iff_of_true BoundarylessManifold.isInteriorPoint p.1.property
  levels r := by
    ext p
    rw [leaf_range]
    exact Subtype.ext_iff
  embedding r := leaf_embedding r
  smooth r := leaf_smooth r
  immersion r := leaf_deriv_injective r

theorem product_gradient (u : I × M → ℝ) (p : I × M) :
    sliceGradient A a.metric clock u p =
      gradient A a.metric u p + act a.T u p • a.T p := by
  rw [sliceGradient, normal_eq]
  rfl

end Curvature.Coarea.ZeroShift
