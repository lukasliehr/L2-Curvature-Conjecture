import Curvature.Geometry.OpticalBasic.Null
import Curvature.Measure.Coarea.FoliationChart.Family

/-!
# Screen and regular sections of an optical phase

The two covectors are tested on the generator and the unit spatial
normal. This gives adapted charts even when another section is empty.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] in
theorem smooth_clock :
    ContMDiff A 𝓘(ℝ,ℝ) ∞ (fun q : I × M => q.1.val) := by
  intro q
  let ψ := box q.1 (chartAt E q.2)
  have hc := box_atlas q.1 (chart_mem_maximalAtlas (I := S) (n := ∞) q.2)
  have hp : q ∈ ψ.source := mem_chart_source (ℝ × E) q
  let L := ContinuousLinearMap.fst ℝ ℝ E
  exact L.contDiff.contMDiff.contMDiffAt.comp q (contMDiffAt_of_mem_maximalAtlas hc hp)

omit [FiniteDimensional ℝ E] in
theorem clock_derivative (v : TangentSpace A p) :
    mvfderiv A (fun q : I × M => q.1.val) p v = (v : ℝ × E).1 := by
  let ψ := box p.1 (chartAt E p.2)
  have hχ := chart_mem_maximalAtlas (I := S) (n := ∞) p.2
  have hc := box_atlas p.1 hχ
  have hp : p ∈ ψ.source := mem_chart_source (ℝ × E) p
  let L := ContinuousLinearMap.fst ℝ ℝ E
  have hd := (contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp)
  have hl := L.differentiableAt.mdifferentiableAt (x := ψ p)
  change mfderiv A 𝓘(ℝ,ℝ) (L ∘ ψ) p v = _
  rw [mfderiv_comp p hl hd,mfderiv_eq_fderiv,L.fderiv]
  have H := congrArg Prod.fst (box_deriv p.1 hχ hp v)
  exact H

theorem du_N (hp : p ∈ U) : mvfderiv A f.u p (f.N p) = -(f.b p)⁻¹ := by
  rw [f.du hp]
  change _ * a.metric p (a.T p + f.N p) (f.N p) = _
  rw [map_add,add_apply,f.orthogonal,f.unit hp,zero_add,mul_one]

theorem screen_iff (hp : p ∈ U) (v : TangentSpace A p) :
    v ∈ (f.screen.fibre p).plane ↔
      mvfderiv A (fun q : I × M => q.1.val) p v = 0 ∧ mvfderiv A f.u p v = 0 := by
  rw [clock_derivative]
  constructor
  · intro hv
    exact ⟨(horizontal_iff a p v).mp hv.1,f.screen_du hp ⟨v,hv⟩⟩
  rintro ⟨ht,hu⟩
  have h := (horizontal_iff a p v).mpr ht
  refine ⟨h,?_⟩
  rw [f.du hp] at hu
  have hl := (mul_eq_zero.mp hu).resolve_left (neg_ne_zero.mpr (inv_ne_zero (f.positive_b hp).ne'))
  change a.metric p (a.T p + f.N p) v = 0 at hl
  rw [map_add,add_apply,h,zero_add] at hl
  exact hl

def levels : Fin 2 → I × M → ℝ := ![fun q => q.1.val, f.u]

theorem smooth_levels (i : Fin 2) : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ (f.levels i) U := by
  fin_cases i
  · exact smooth_clock.contMDiffOn
  · exact f.smooth

theorem independent (p : I × M) (hp : p ∈ U) :
    LinearIndependent ℝ (fun i => mvfderiv A (f.levels i) p) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  rw [Fin.sum_univ_two] at hc
  have he (v : TangentSpace A p) :
      c 0 * mvfderiv A (fun q : I × M => q.1.val) p v + c 1 * mvfderiv A f.u p v = 0 :=
    DFunLike.congr_fun hc v
  have hn := he (f.N p)
  rw [clock_derivative,f.horizontal_N,mul_zero,zero_add,f.du_N hp] at hn
  have h₁ := (mul_eq_zero.mp hn).resolve_right (neg_ne_zero.mpr (inv_ne_zero (f.positive_b hp).ne'))
  have ht := he (a.T p)
  rw [h₁,zero_mul,add_zero,clock_derivative] at ht
  change c 0 * ((a.lapseValue p)⁻¹ * 1) = 0 at ht
  rw [mul_one] at ht
  have h₀ := (mul_eq_zero.mp ht).resolve_right (inv_ne_zero (a.lapse_pos p).ne')
  fin_cases i
  · exact h₀
  · exact h₁

theorem screen_ker (hp : p ∈ U) :
    (f.screen.fibre p).plane = ⨅ i, LinearMap.ker (mvfderiv A (f.levels i) p).toLinearMap := by
  ext v
  rw [f.screen_iff hp,Submodule.mem_iInf]
  constructor
  · rintro ⟨h₀,h₁⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
  exact fun h => ⟨h 0,h 1⟩

theorem direct (hp : p ∈ U) :
    IsCompl (f.screen.fibre p).plane
      (Submodule.span ℝ ({a.T p,f.N p} : Set (TangentSpace A p))) ∧
    IsCompl (f.screen.fibre p).plane
      (Submodule.span ℝ ({f.L p,f.Lbar p} : Set (TangentSpace A p))) := by
  have h : IsCompl (f.screen.fibre p).plane
      (Submodule.span ℝ ({a.T p,f.N p} : Set (TangentSpace A p))) :=
    (f.screen.validAt hp).complementary
  refine ⟨h,?_⟩
  suffices Submodule.span ℝ ({f.L p,f.Lbar p} : Set (TangentSpace A p)) =
      Submodule.span ℝ ({a.T p,f.N p} : Set (TangentSpace A p)) by rwa [this]
  ext v
  rw [Submodule.mem_span_pair,Submodule.mem_span_pair]
  change (∃ x y : ℝ, x • (a.T p + f.N p) + y • (a.T p - f.N p) = v) ↔ _
  constructor
  · rintro ⟨x,y,rfl⟩
    exact ⟨x+y,x-y,by rw [add_smul,sub_smul,smul_add,smul_sub]; abel⟩
  rintro ⟨x,y,rfl⟩
  refine ⟨(x+y)/2,(x-y)/2,?_⟩
  module

end Curvature.Optical.Phase
