import Curvature.Exterior.GraphJets.Differentiated.Hessian

/-!
# Exact labelled Leibniz rule for the graph equation

In `st:fd094-1:graph-jets`, give each position its own label,
including repeated spatial directions. Only the empty subset leaves
the principal coefficient undifferentiated.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphJets

open Einstein (SpatialVector Mat)
open Interior (O J)
open Extension.Ball.Density (D₂)
open Optical.Partition (D D_empty D_smooth)
open Sobolev (axis directional)
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}
    {ι : Type} [DecidableEq ι]

theorem J_contract (B : SpatialVector → Mat 3) (g : SpatialVector → ℝ) (z : SpatialVector) :
    J B 0 g z = contract (B z) (D₂ g z) := by
  rw [J,Pi.zero_apply,inner_zero_left,add_zero]
  rfl

variable (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8))

include h ht hz

theorem labelled (I : Finset ι) (v : ι → SpatialVector) :
    D I v (forcing d Y t) z = ∑ S ∈ I.powerset,
      contract (D S v (A d Y t) z) (D₂ (D (I \ S) v (u d Y t)) z) := by
  have he : forcing d Y t =ᶠ[𝓝 z] fun x => contract (A d Y t x) (D₂ (u d Y t) x) :=
    (isOpen_ball.eventually_mem hz).mono fun _ hx => (maximal_trace h ht hx).symm
  have hb := Optical.Partition.bilinear isOpen_ball (A_smooth h ht)
    (hessian_smooth isOpen_ball (u_smooth h ht)) contract I v hz
  have hd : D I v (forcing d Y t) z =
      D I v (fun x => contract (A d Y t x) (D₂ (u d Y t) x)) z :=
    (Sobolev.directional_congr he _).eq_of_nhds
  refine hd.trans (hb.trans (Finset.sum_congr rfl fun S _ => ?_))
  rw [commute_hessian isOpen_ball (u_smooth h ht) hz]

theorem differentiated (I : Finset ι) (v : ι → SpatialVector) :
    J (A d Y t) 0 (D I v (u d Y t)) z =
      D I v (forcing d Y t) z - ∑ S ∈ I.powerset.erase ∅,
        contract (D S v (A d Y t) z) (D₂ (D (I \ S) v (u d Y t)) z) := by
  rw [labelled h ht hz,← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset I),D_empty,
    Finset.sdiff_empty,add_sub_cancel_left,J_contract]

theorem first_equation (i : Fin 3) :
    J (A d Y t) 0 (directional [axis i] (u d Y t)) z =
      fderiv ℝ (forcing d Y t) z (axis i) -
        contract (fderiv ℝ (A d Y t) z (axis i)) (D₂ (u d Y t) z) := by
  have hs : ({i} : Finset (Fin 3)).powerset.erase ∅ = {{i}} := by
    ext B
    simp [Finset.subset_singleton_iff]
    exact ⟨fun h => h.2.resolve_left h.1,fun e => ⟨by rw [e]; simp,Or.inr e⟩⟩
  have he := differentiated h ht hz {i} axis
  rw [hs,Finset.sum_singleton,Finset.sdiff_self,D_empty] at he
  simp only [D,Finset.toList_singleton,List.map_cons,List.map_nil] at he
  exact he

theorem first_source_bound (i : Fin 3) :
    ‖J (A d Y t) 0 (directional [axis i] (u d Y t)) z‖ ≤
      ‖fderiv ℝ (forcing d Y t) z‖ +
      ‖(fderiv ℝ (A d Y t) z : Chart.Lin SpatialVector (Mat 3))‖ * ‖D₂ (u d Y t) z‖ := by
  rw [first_equation h ht hz]
  refine (norm_sub_le ..).trans (add_le_add ?_ ((contract_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))))
  · simpa only [Sobolev.norm_axis,mul_one] using (fderiv ℝ (forcing d Y t) z).le_opNorm (axis i)
  · simpa only [Sobolev.norm_axis,mul_one] using (fderiv ℝ (A d Y t) z).le_opNorm (axis i)

end Curvature.Exterior.GraphJets
