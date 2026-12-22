import Curvature.FIO.Branch.Product

/-!
# Uniform bounds through spatial order eight

Lemma 26.3 (`st:fio-b:regularization`). The constant is chosen
before the sign and the scale. Bounds use the full multilinear
operator norm and include all frequencies for the spatial jets
and their differences.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Branch.Data
open Optical.NormalData (plus minus signs)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (d : Data) (σ : Sign) (N : Scale)

theorem jets_V (j : ℕ) (x ξ : X) :
    jets j (d.V σ N) x ξ = d.τ N ξ • jets j (d.W σ) x ξ :=
  iteratedFDeriv_const_smul_apply' (a := d.τ N ξ)
    ((d.smooth_W_x σ ξ).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))

structure Uniform (C : ℝ) : Prop where
  phase : ∀ (N : Scale) (x : X), FrequencyBounds C (d.V σ N x)
  jet : ∀ (N : Scale) (j : ℕ), j ≤ 8 → ∀ x : X, FrequencyBounds C (jets j (d.V σ N) x)

theorem Uniform.mono {d : Data} {σ : Sign} {C A : ℝ} (h : d.Uniform σ C) (hle : C ≤ A) :
    d.Uniform σ A :=
  ⟨fun n x => (h.phase n x).mono hle,fun n j hj x => (h.jet n j hj x).mono hle⟩

theorem uniform_sign : ∃ C : ℝ, 1 ≤ C ∧ d.Uniform σ C := by
  obtain ⟨C,hC,hb⟩ := d.cutoff_bounds (d.homogeneous σ)
  choose A hA ha using fun i : Fin 9 =>
    d.cutoff_bounds ((d.homogeneous σ).spatial_jet d.compact i.val)
  have he (i : Fin 9) : 0 ≤ A i := zero_le_one.trans (hA i)
  have hsum : C ≤ C + ∑ i, A i :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => he i)
  refine ⟨_,hC.trans hsum,fun n x => (hb n x).mono hsum,fun n j hj x => ?_⟩
  let i : Fin 9 := ⟨j,Nat.lt_succ_of_le hj⟩
  have hi : A i ≤ ∑ j, A j := Finset.single_le_sum (f := A) (fun k _ => he k)
    (Finset.mem_univ i)
  rw [funext (d.jets_V σ n j x)]
  exact (ha i n x).mono (hi.trans (le_add_of_nonneg_left (zero_le_one.trans hC)))

theorem uniform_exists : ∃ C : ℝ, 1 ≤ C ∧ ∀ σ, d.Uniform σ C := by
  obtain ⟨A,hA,hp⟩ := d.uniform_sign plus
  obtain ⟨B,_,hm⟩ := d.uniform_sign minus
  refine ⟨max A B,hA.trans (le_max_left ..),fun σ => ?_⟩
  rcases signs σ with rfl|rfl
  · exact hp.mono (le_max_left ..)
  · exact hm.mono (le_max_right ..)

def constant : ℝ := d.uniform_exists.choose

theorem constant_one : 1 ≤ d.constant := d.uniform_exists.choose_spec.1

theorem constant_pos : 0 < d.constant := zero_lt_one.trans_le d.constant_one

theorem bounds : d.Uniform σ d.constant := d.uniform_exists.choose_spec.2 σ

theorem spatial_bound (j : ℕ) (hj : j ≤ 8) (x ξ : X) :
    ‖iteratedFDeriv ℝ j (fun y => d.V σ N y ξ) x‖ ≤ d.constant * ‖ξ‖ :=
  ((d.bounds σ).jet N j hj x).size ξ

theorem spatial_diff_bound (j : ℕ) (hj : j ≤ 8) (x ξ ζ : X) :
    ‖iteratedFDeriv ℝ j (fun y => d.V σ N y ξ) x -
      iteratedFDeriv ℝ j (fun y => d.V σ N y ζ) x‖ ≤ d.constant * ‖ξ-ζ‖ :=
  ((d.bounds σ).jet N j hj x).difference ξ ζ

theorem spatial_first (j : ℕ) (hj : j ≤ 8) (x : X) {ξ : X} (hξ : ξ ≠ 0) :
    ‖fderiv ℝ (jets j (d.V σ N) x) ξ‖ ≤ d.constant :=
  ((d.bounds σ).jet N j hj x).first ξ hξ

private theorem second_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {C : ℝ} (h : FrequencyBounds C f) {ξ : X} (hξ : ξ ≠ 0) :
    ‖iteratedFDeriv ℝ 2 f ξ‖ ≤ C / ‖ξ‖ := by
  rw [norm_two]
  exact (le_div_iff₀' (norm_pos_iff.mpr hξ)).mpr (h.second ξ hξ)

theorem spatial_second (j : ℕ) (hj : j ≤ 8) (x : X) {ξ : X} (hξ : ξ ≠ 0) :
    ‖iteratedFDeriv ℝ 2 (jets j (d.V σ N) x) ξ‖ ≤ d.constant / ‖ξ‖ :=
  second_le ((d.bounds σ).jet N j hj x) hξ

theorem ξ_deriv (x : X) {ξ : X} (hξ : ξ ≠ 0) :
    fderiv ℝ (d.Φ σ N x) ξ =
      (InnerProductSpace.toDual ℝ X) x + fderiv ℝ (d.V σ N x) ξ := by
  have hd := (((d.bounds σ).phase N x).smooth.contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hξ)).differentiableAt (by simp)
  exact (((InnerProductSpace.toDual ℝ X) x).hasFDerivAt.add hd.hasFDerivAt).fderiv

theorem ξ_second (x : X) {ξ : X} (hξ : ξ ≠ 0) :
    ‖fderiv ℝ (fderiv ℝ (d.Φ σ N x)) ξ‖ ≤ d.constant / ‖ξ‖ := by
  have he : fderiv ℝ (d.Φ σ N x) =ᶠ[𝓝 ξ] fun η =>
      (InnerProductSpace.toDual ℝ X) x + fderiv ℝ (d.V σ N x) η :=
    (isClosed_singleton.isOpen_compl.eventually_mem
      (show ξ ∈ ({0}ᶜ : Set X) from hξ)).mono fun _ h => d.ξ_deriv σ N x h
  rw [he.fderiv_eq (𝕜 := ℝ),fderiv_const_add]
  exact (le_div_iff₀' (norm_pos_iff.mpr hξ)).mpr (((d.bounds σ).phase N x).second ξ hξ)

end Curvature.FIO.Branch.Data
