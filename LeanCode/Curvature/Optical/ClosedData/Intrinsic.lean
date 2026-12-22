import Curvature.Optical.ClosedData.Screen

/-!
# The intrinsic tangent fibres of a closed normal product

For `st:x3-098:closed-optical-data`, keep the ambient time axis
and the actual spatial tangent space also at a time face. The
metric and the screen pairings agree with the product-chart formulas.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)

def metric (p : ℝ × M) : LinearMap.BilinForm ℝ (ℝ × TangentSpace S p.2) := by
  refine LinearMap.mk₂ ℝ
    (fun u v => -(d.ambient.n p)^2 * u.1 * v.1 + d.ambient.h p.1 p.2 u.2 v.2)
    ?_ ?_ ?_ ?_ <;> intros <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,map_add,add_apply,map_smul,smul_apply,smul_eq_mul] <;> ring

theorem metric_apply (p : ℝ × M) (u v : ℝ × TangentSpace S p.2) :
    d.metric p u v = -(d.ambient.n p)^2 * u.1 * v.1 + d.ambient.h p.1 p.2 u.2 v.2 := rfl

theorem metric_symm (hp : p ∈ cylinder a c M) (u v : ℝ × TangentSpace S p.2) :
    d.metric p u v = d.metric p v u := by
  rw [metric_apply,metric_apply,mul_right_comm,(d.riemannian p.1 hp.1).symm p.2]

theorem metric_nondegenerate (hp : p ∈ cylinder a c M) : (d.metric p).Nondegenerate := by
  have H (u : ℝ × TangentSpace S p.2) (hu : ∀ v, d.metric p u v = 0) : u = 0 := by
    have ht := hu (1,0)
    rw [metric_apply,mul_one,map_zero,add_zero] at ht
    refine Prod.ext ((mul_eq_zero.mp ht).resolve_left
      (neg_ne_zero.mpr (pow_ne_zero 2 (d.positive p.1 hp.1 p.2).ne'))) ?_
    apply (d.riemannian p.1 hp.1).nondegenerate p.2
    ext v
    simpa only [Prod.snd_zero,metric_apply,mul_zero,zero_add,map_zero,zero_apply] using hu (0,v)
  exact ⟨H,fun u hu => H u fun v => (d.metric_symm hp u v).trans (hu v)⟩

def flat (p : ℝ × M) (hp : p ∈ d.domain) :
    (ℝ × TangentSpace S p.2) ≃ₗ[ℝ] Dual ℝ (ℝ × TangentSpace S p.2) :=
  letI := tangent_finite S p.2
  (d.metric p).toDual (d.metric_nondegenerate hp.1)

theorem flat_apply (p : ℝ × M) (hp : p ∈ d.domain) (u v : ℝ × TangentSpace S p.2) :
    d.flat p hp u v = -(d.ambient.n p)^2 * u.1 * v.1 + d.ambient.h p.1 p.2 u.2 v.2 := rfl

theorem flat_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (u v : ℝ × TangentSpace S p.2) :
    d.flat p hp u v = d.metricIn χ (coords χ p) (u.1,differential hχ hx u.2)
      (v.1,differential hχ hx v.2) := by
  rw [flat_apply,metricIn_apply,d.lapseIn_eq hx]
  exact congrArg (_ + ·) (d.spatialIn_pair hχ hx u.2 v.2).symm

def screen (p : ℝ × M) (hp : p ∈ d.domain) : Screen (ℝ × TangentSpace S p.2) :=
  ⟨d.flat p hp,d.T p,d.V p⟩

theorem T_pair (hp : p ∈ d.domain) (v : ℝ × TangentSpace S p.2) :
    d.flat p hp (d.T p) v = -d.ambient.n p * v.1 := by
  rw [flat_apply,T]
  simp only [map_zero,zero_apply,add_zero]
  have hn := d.positive p.1 hp.1.1 p.2
  field_simp

theorem V_pair (hp : p ∈ d.domain) (v : ℝ × TangentSpace S p.2) :
    d.flat p hp (d.V p) v = d.b p * mvfderiv S (fun x => d.U (p.1,x)) p.2 v.2 := by
  rw [flat_apply,V,gradU]
  simp only [mul_zero,zero_mul,zero_add,map_smul,smul_apply,smul_eq_mul,
    (d.riemannian p.1 hp.1.1).toSmoothMetric.gradient_pairing]

theorem screen_iff (hp : p ∈ d.domain) (v : ℝ × TangentSpace S p.2) :
    v ∈ (d.screen p hp).plane ↔ v.1 = 0 ∧ mvfderiv S (fun x => d.U (p.1,x)) p.2 v.2 = 0 := by
  rw [Screen.mem,screen]
  simp only [d.T_pair hp,d.V_pair hp,mul_eq_zero,neg_eq_zero,
    show d.ambient.n p ≠ 0 from (d.positive p.1 hp.1.1 p.2).ne',(d.b_pos hp).ne',false_or]

theorem screen_valid (hp : p ∈ d.domain) : (d.screen p hp).Valid := by
  refine ⟨d.metric_symm hp.1,?_,?_,?_,?_⟩
  · change d.flat p hp (d.T p) (d.T p) = _
    rw [d.T_pair hp,T,neg_mul,mul_inv_cancel₀ (d.positive p.1 hp.1.1 p.2).ne']
  · change d.flat p hp (d.V p) (d.V p) = _
    rw [flat_apply,d.V_unit hp,show (d.V p).1 = 0 from rfl,mul_zero,zero_add]
  · change d.flat p hp (d.T p) (d.V p) = _
    rw [d.T_pair hp,show (d.V p).1 = 0 from rfl,mul_zero]
  · intro x hx
    have ht := ((d.screen_iff hp x.val).mp x.property).1
    have hn : x.val.2 ≠ 0 := fun h => hx (Subtype.ext (Prod.ext ht h))
    change 0 < d.flat p hp x.val x.val
    rw [flat_apply,ht,mul_zero,zero_add]
    exact (d.riemannian p.1 hp.1.1).positive _ _ hn

end Curvature.Optical.ClosedData
