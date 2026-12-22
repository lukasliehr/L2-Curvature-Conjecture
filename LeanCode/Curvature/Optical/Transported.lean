import Curvature.Optical.Transported.Projection
import Curvature.Optical.Transported.Open

/-!
# Screen connection in transported coordinates

Lemma 78.1 (`st:fm113-1:transported-connection`). In an open face chart
`OpenFace.Dt_Z`, `OpenFace.metric_derivative` and `OpenFace.Dt_covector`
use the intrinsic connection of the given normal optical data. With
closed data `Transported.Dt_Z`, `Transported.metric_derivative` and
`Transported.Dt_covector` hold throughout the relatively open face,
including both time caps. The covector statement on the closed side
uses the common tensor operation `SectionCurl.Dt`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Transported.OpenFace

open Sharp (X)
open Sharp.Frame (basis)
open NormalFoliation
open Chart (gram)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {W : Set (ℝ × X)} {H : ℝ × X → I × M}
    {u : ℝ} (P : OpenFace f W H u) {z : ℝ × X}

local notation "A" => 𝓘(ℝ,ℝ × E)

def G (z : ℝ × X) := (gram (P.γ z) basis)⁻¹

theorem γ_pos (hz : z ∈ W) (v : X) (hv : v ≠ 0) : 0 < P.γ z v v := by
  apply (f.screen.validAt (P.maps hz)).positive ⟨_,P.mem hz v⟩
  intro he
  exact hv (P.injective hz ((congrArg Subtype.val he).trans (map_zero (P.Z z)).symm))

theorem γ_invertible (hz : z ∈ W) : (P.γ z).IsInvertible := by
  apply Chart.Form.invertible_of_injective
  intro v w he
  by_contra hn
  have hp := P.γ_pos hz (v-w) (sub_ne_zero.mpr hn)
  rw [map_sub (P.γ z),he,sub_self,zero_apply] at hp
  exact lt_irrefl _ hp

theorem spans (hz : z ∈ W) (Y : TangentSpace A (H z))
    (hY : Y ∈ (f.screen.fibre (H z)).plane) : ∃ v, P.Z z v = Y := by
  letI := tangent_finite A (H z)
  let L := (P.Z z).toLinearMap.codRestrict _ (P.mem hz)
  have hi : Function.Injective L :=
    fun _ _ he => P.injective hz (congrArg Subtype.val he)
  have hr : finrank ℝ X = finrank ℝ (f.screen.fibre (H z)).plane :=
    (show finrank ℝ X = 2 from finrank_euclideanSpace_fin).trans (f.screen_rank (P.maps hz)).symm
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) hr).mp
    hi ⟨_,hY⟩
  exact ⟨v,congrArg Subtype.val hv⟩

theorem Dt_Z (hz : z ∈ W) (i : Fin 2) :
    (f.screen.fibre (H z)).proj (P.derivativeZ z (basis i)) =
      ∑ j, (∑ k, P.K z (basis i) (basis k) * P.G z k j) • P.Z z (basis j) := by
  have h : Chart.IsMetricOn (fun _ : X => P.γ z) univ :=
    ⟨isOpen_univ,contDiffOn_const,fun _ _ v w => a.metric_symm _ (P.Z z v) (P.Z z w),
      fun _ _ => P.γ_invertible hz⟩
  obtain ⟨v,hv⟩ := P.spans hz _ ((f.screen.validAt (P.maps hz)).proj_mem
    (P.derivativeZ z (basis i)))
  have he (k : Fin 2) : P.γ z v (basis k) = P.K z (basis i) (basis k) := by
    change a.metric (H z) (P.Z z v) (P.Z z (basis k)) = _
    rw [hv,← P.derivativeZ_pair hz]
    exact (f.screen.fibre (H z)).proj_pair _ ⟨_,P.mem hz (basis k)⟩
  have hc (j : Fin 2) : basis.repr v j = ∑ k, P.K z (basis i) (basis k) * P.G z k j := by
    rw [h.coord_inverse_gram (mem_univ 0) basis]
    exact Finset.sum_congr rfl fun k _ => by
      rw [he,h.inverse_gram_symm (mem_univ 0) basis j k,mul_comm]
      rfl
  rw [← hv,← basis.sum_repr v,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,hc]

/-- Pull a screen covector back to the moving basis. Any spacetime
extension gives the same dual rule because the vector slot is projected. -/
def dualTime (p : ∀ y, Dual ℝ (TangentSpace A (H y))) (z : ℝ × X) (i : Fin 2) :=
  deriv (fun t => p (t,z.2) (P.Z (t,z.2) (basis i))) z.1 -
    p z ((f.screen.fibre (H z)).proj (P.derivativeZ z (basis i)))

theorem Dt_covector (hz : z ∈ W) (p : ∀ y, Dual ℝ (TangentSpace A (H y))) (i : Fin 2) :
    P.dualTime p z i =
      deriv (fun t => p (t,z.2) (P.Z (t,z.2) (basis i))) z.1 -
      ∑ k, ∑ j, P.K z (basis i) (basis k) * P.G z k j * p z (P.Z z (basis j)) := by
  rw [dualTime,P.Dt_Z hz]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_mul]
  exact congrArg (_ - ·) Finset.sum_comm

end Curvature.Optical.Transported.OpenFace
