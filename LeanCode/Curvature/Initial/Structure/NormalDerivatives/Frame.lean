import Curvature.Initial.Structure.NormalDerivatives.Basic

/-!
# Lengths in any orthonormal frame

For Lemma 53.16 (`st:x3-067:normal-derivatives`), use actual
square sums over every argument. Projections may be taken on the
input slots in the ambient space. The second projection in the
tangential Hessian bound costs no constant.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

local notation "N" => normal g u
local notation "a" => lapse g u
local notation "Vₐ" => dP g u (lapse g u)

namespace NormalDerivatives

local notation "T" => TangentSpace I p
abbrev R2 := Fin 3 × Fin 3
abbrev R3 := Fin 3 × Fin 3 × Fin 3


def length {ι : Type*} [Fintype ι] (A : ι → ℝ) :=
  ‖(WithLp.toLp 2 A : EuclideanSpace ℝ ι)‖

section
variable {ι : Type*} [Fintype ι] (A B : ι → ℝ)

theorem nonneg : 0 ≤ length A := norm_nonneg _

theorem square : length A ^ 2 = ∑ i, A i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 A)

theorem entry (i : ι) : |A i| ≤ length A :=
  PiLp.norm_apply_le (WithLp.toLp 2 A : EuclideanSpace ℝ ι) i

theorem compare {c : ℝ} (h : ∀ i, |A i - B i| ≤ c) :
    length A ≤ length B + Fintype.card ι * c := by
  let aa := (WithLp.toLp 2 A : EuclideanSpace ℝ ι)
  let b := (WithLp.toLp 2 B : EuclideanSpace ℝ ι)
  have he : ‖aa - b‖ ≤ ∑ i, |A i - B i| := by
    apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [aa,b,PiLp.sub_apply,WithLp.ofLp_toLp,sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i => |A i - B i|) (fun _ _ => abs_nonneg _)
  have hh : ‖aa - b‖ ≤ Fintype.card ι * c := by
    simpa using he.trans (Finset.sum_le_sum (fun i _ => h i))
  exact (norm_le_norm_sub_add aa b).trans ((add_le_add hh le_rfl).trans_eq (add_comm _ _))

end

def da (g : BilinearField I M) (u : M → ℝ) (p : M) :=
  Real.sqrt (g p (gradient I g (lapse g u) p) (gradient I g (lapse g u) p))

def second (p : M) (fr : Basis (Fin 3) ℝ (TangentSpace I p)) :=
  length fun i : R2 => D.theta p (fr i.1) (fr i.2)

def hess (p : M) (fr : Basis (Fin 3) ℝ (TangentSpace I p)) :=
  length fun i : R2 => D.lapseHessian p (proj g u p (fr i.1)) (fr i.2)

def firstN (p : M) (fr : Basis (Fin 3) ℝ (TangentSpace I p)) :=
  length fun i : R2 => g p (D.metric.vectorDerivative N p (fr i.1)) (fr i.2)

def tangentV (p : M) (fr : Basis (Fin 3) ℝ (TangentSpace I p)) :=
  length fun i : R2 => D.covV p (proj g u p (fr i.1)) (fr i.2)

variable {fr : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,V) p)} (he : Observer.OrthoFrame (ι := Fin 3) (g p).toBilinForm fr)

include D in
theorem proj_sq (hp : p ∈ U) (v : T) :
    g p (proj g u p v) (proj g u p v) = g p v v - g p (N p) v ^ 2 := by
  simp only [proj_apply,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
    D.unit hp,D.metric.symm p v (N p)]
  ring

include he

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem g_sq (v : T) : g p v v = ∑ i : Fin 3, g p v (fr i) ^ 2 := by
  have hh (i : Fin 3) : g p v (fr i) = fr.repr v i := he.coord v i
  simp_rw [hh]
  exact he.squared v

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem coord_sq (v : T) (i : Fin 3) : (g p v (fr i))^2 ≤ g p v v := by
  rw [g_sq he]
  exact Finset.single_le_sum (f := fun j => g p v (fr j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem g_nonneg (v : T) : 0 ≤ g p v v :=
  (sq_nonneg _).trans (coord_sq he v 0)

include D

theorem n_le (hp : p ∈ U) (i : Fin 3) : |g p (N p) (fr i)| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  exact (coord_sq he (N p) i).trans_eq (D.unit hp)

omit D [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem a_sq : da g u p ^ 2 = g p (gradient I g a p) (gradient I g a p) :=
  Real.sq_sqrt (g_nonneg he _)

theorem q_le (hp : p ∈ U) : |q g u p| ≤ da g u p := by
  have hh : g p (N p) (gradient I g a p) = q g u p :=
    (D.metric.symm p _ _).trans (D.metric.gradient_pairing a p _)
  have hg := g_nonneg he (Vₐ p)
  unfold dP at hg
  rw [proj_sq D hp,hh] at hg
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)

theorem v_sq (hp : p ∈ U) : g p (Vₐ p) (Vₐ p) ≤ da g u p ^ 2 := by
  rw [a_sq he,dP,proj_sq D hp]
  exact sub_le_self _ (sq_nonneg _)

theorem v_le (hp : p ∈ U) (i : Fin 3) : |g p (Vₐ p) (fr i)| ≤ da g u p := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs]
  exact (coord_sq he _ i).trans (v_sq D he hp)

theorem double_projection (hp : p ∈ U) :
    length (fun i : R2 => D.lapseHessian p (proj g u p (fr i.1)) (proj g u p (fr i.2))) ≤
      hess D p fr := by
  apply le_of_sq_le_sq _ (nonneg _)
  rw [square,square,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [lapseHessian,D.hessian_value D.smooth_lapse hp]
  refine Finset.sum_le_sum fun i _ => ?_
  let v := D.metric.vectorDerivative (gradient I g a) p (proj g u p (fr i))
  have heq (j : Fin 3) : g p v (proj g u p (fr j)) = g p (proj g u p v) (fr j) := by
    rw [proj_apply,proj_apply,map_sub,map_smul,map_sub,map_smul,sub_apply,smul_apply,
      D.metric.symm p v (N p),smul_eq_mul,smul_eq_mul,mul_comm]
  change ∑ j, (g p v (proj g u p (fr j)))^2 ≤ ∑ j, (g p v (fr j))^2
  simp_rw [heq]
  rw [← g_sq he,← g_sq he,proj_sq D hp]
  exact sub_le_self _ (sq_nonneg _)

end NormalDerivatives
end Curvature.Initial.LocalLevels.Data
