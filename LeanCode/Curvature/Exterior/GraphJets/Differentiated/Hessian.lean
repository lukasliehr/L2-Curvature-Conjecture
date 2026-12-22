import Curvature.Exterior.GraphJets.Equation
import Curvature.Exterior.Interior.Cutoff.RealTest
import Curvature.Optical.Partition.Bilinear
import Curvature.Optical.Partition.Blocks
import Curvature.Optical.JetProducts

/-!
# Commuting labelled derivatives with the Cartesian Hessian

For `st:fd094-1:graph-jets`, the ordered Hessian has nine entries,
including both orders of the mixed partials. Its Euclidean length
costs at most a factor three over the multilinear operator norm.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphJets

open Einstein (SpatialVector Mat)
open Interior.Cutoff (Array₂)
open Extension.Ball.Density (D₂ H_apply second)
open Sobolev (axis directional)
open Optical.Partition (D D_empty D_enum D_smooth label injective_label mem_label)
open Graph.JetBound (finite)

set_option synthInstance.maxSize 3072

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z : SpatialVector}
    {Ω : Set SpatialVector} {g : SpatialVector → ℝ} {a : SpatialVector → E}

def contract : Mat 3 →L[ℝ] Array₂ →L[ℝ] ℝ :=
  let B : Mat 3 →ₗ[ℝ] Array₂ →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun A T => ∑ i, ∑ k, A i k * T i k)
      (by intros; simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib])
      (by intros; simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc])
      (by intros; simp only [PiLp.add_apply,mul_add,Finset.sum_add_distrib])
      (by intros; simp only [PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm])
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

theorem contract_le (A : Mat 3) (T : Array₂) : ‖contract A T‖ ≤ ‖A‖ * ‖T‖ :=
  Interior.Cutoff.contract_le A T

private def array : Chart.Lin (Chart.Lin SpatialVector (Chart.Lin SpatialVector ℝ)) Array₂ :=
  LinearMap.toContinuousLinearMap {
    toFun := second
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

private theorem array_norm : ‖array‖ ≤ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro L
  have he (i k : Fin 3) : ‖array L i k‖ ≤ ‖L‖ := by
    change ‖L (axis i) (axis k)‖ ≤ _
    simpa only [Sobolev.norm_axis,mul_one] using
      (L (axis i)).le_of_opNorm_le (L.le_opNorm _) (axis k)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.gradient_norm_sq]
  simp_rw [Sobolev.gradient_norm_sq]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    pow_le_pow_left₀ (norm_nonneg _) (he i k) 2).trans_eq ?_
  simp
  ring

theorem hessian_smooth (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiffOn ℝ ∞ (D₂ g) Ω :=
  array.contDiff.comp_contDiffOn
    ((hg.fderiv_of_isOpen ho (m := ∞) (by simp)).fderiv_of_isOpen ho (m := ∞) (by simp))

theorem hessian_operator (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) (hz : z ∈ Ω) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (D₂ g) z‖ ≤ 3 * ‖iteratedFDeriv ℝ (n+2) g z‖ := by
  have hh := ((hg.contDiffAt (ho.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp)
  have he := array.norm_iteratedFDeriv_comp_left hh (finite n)
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv] at he
  exact he.trans (mul_le_mul_of_nonneg_right array_norm (norm_nonneg _))

private theorem post (L : E →L[ℝ] F) (ho : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hz : z ∈ Ω) (I : Finset ι) (v : ι → SpatialVector) :
    D I v (L ∘ a) z = L (D I v a z) := by
  rw [D_enum ho (L.contDiff.comp_contDiffOn ha) hz I v (label I) (injective_label I)
    (mem_label I),D_enum ho ha hz I v (label I) (injective_label I) (mem_label I),
    L.iteratedFDeriv_comp_left (ha.contDiffAt (ho.mem_nhds hz)) (finite _)]
  rfl

theorem append_word (l k : List SpatialVector) (a : SpatialVector → E) :
    directional (l++k) a = directional l (directional k a) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,directional,ih]

theorem commute_hessian (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) (hz : z ∈ Ω)
    (I : Finset ι) (v : ι → SpatialVector) :
    D I v (D₂ g) z = D₂ (D I v g) z := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro k
  let L : Array₂ →L[ℝ] ℝ := (EuclideanSpace.proj k).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => SpatialVector) i)
  have he : L ∘ D₂ g =ᶠ[𝓝 z] directional [axis i,axis k] g :=
    (ho.eventually_mem hz).mono fun _ hx =>
      (H_apply (hg.contDiffAt (ho.mem_nhds hx)) (axis i) (axis k)).symm
  have hd := H_apply ((D_smooth ho hg I v).contDiffAt (ho.mem_nhds hz)) (axis i) (axis k)
  change L (D I v (D₂ g) z) = _
  rw [← post L ho (hessian_smooth ho hg) hz]
  refine Eq.trans ?_ hd
  rw [D,(Sobolev.directional_congr he _).eq_of_nhds,← append_word]
  exact Sobolev.directional_perm ho (hg.of_le (finite _)) le_rfl List.perm_append_comm hz

end Curvature.Exterior.GraphJets
