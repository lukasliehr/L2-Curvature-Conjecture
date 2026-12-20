import Curvature.Angular.Arc
import Curvature.Angular.Arc.Lifting
import Curvature.Angular.Arc.Local
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Angular inverse from short paths

Part 12, Lemma 84.2 (`st:fm119-1:sphere-inverse`). The upper bound on the
tangent differential is stated on all tangent vectors, with lengths measured
in the two ambient spaces. A shortest arc between points of one fibre maps
to a loop of length less than twice π. It avoids the antipode, hence lies
in a single stereographic chart.
-/

open Metric Module Set Real
open scoped unitInterval Manifold ContDiff

namespace Curvature.Angular

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [hE : Fact (finrank ℝ E = 2 + 1)] [hF : Fact (finrank ℝ F = 2 + 1)]
local notation "S" => sphere (0 : E) 1
local notation "T" => sphere (0 : F) 1

/-- A constant speed bound on a C¹ curve controls every subarc. -/
theorem roundAngle_le_of_speed_bound {a b : ℝ} (hab : a ≤ b) {c : ℝ → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c) {L : ℝ}
    (hs : ∀ t, ‖deriv (fun s ↦ (c s : E)) t‖ ≤ L) :
    roundAngle (c a) (c b) ≤ (b - a) * L := by
  have h : ContDiff ℝ 1 (fun t ↦ (c t : E)) :=
    contMDiff_iff_contDiff.mp (contMDiff_coe_sphere.comp hc)
  have he := roundAngle_le_integral hab c h.continuous.continuousOn
    (fun t _ ↦ h.differentiable one_ne_zero t) (B := fun _ ↦ L)
    (fun t _ ↦ hs t) intervalIntegrable_const
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using he

/-- A closed unit-interval path with speed strictly below twice π cannot
hit the antipode of its basepoint. -/
theorem short_loop_avoids_antipode {c : ℝ → S} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c)
    {L : ℝ} (hs : ∀ t, ‖deriv (fun s ↦ (c s : E)) t‖ ≤ L)
    (hL : L < 2 * π) (hloop : c 0 = c 1) (t : I) : c t ≠ -c 0 := by
  intro he
  have ha := roundAngle_le_of_speed_bound t.property.1 hc hs
  have hb := roundAngle_le_of_speed_bound t.property.2 hc hs
  rw [he, roundAngle_neg] at ha
  rw [← hloop, he, roundAngle_comm, roundAngle_neg] at hb
  nlinarith

/-- The upper differential bound controls the speed of the image of
a constant-speed source path. -/
theorem image_speed {f : S → T} (hf : ContMDiff (𝓡 2) (𝓡 2) 1 f) {K : ℝ}
    (hdf : ∀ x v, ‖tangentIncl (f x) (mfderiv (𝓡 2) (𝓡 2) f x v)‖ ≤ K * ‖tangentIncl x v‖)
    {c : ℝ → S} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c) {L : ℝ}
    (hs : ∀ t, ‖deriv (fun s ↦ (c s : E)) t‖ = L) (t : ℝ) :
    ‖deriv (fun s ↦ (f (c s) : F)) t‖ ≤ K * L := by
  rw [deriv_sphere_map hc hf]
  exact (hdf _ _).trans_eq (by rw [tangentIncl_velocity hc, hs])

/-- Lemma 84.2. Injectivity of the differential suffices because the
two tangent planes have the same dimension. The inverse is smooth. -/
theorem sphere_inverse {f : S → T} (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 2) f x))
    {K : ℝ} (hK₀ : 0 ≤ K) (hK : K < 2)
    (hdf : ∀ x v, ‖tangentIncl (f x) (mfderiv (𝓡 2) (𝓡 2) f x v)‖ ≤ K * ‖tangentIncl x v‖) :
    ∃ d : Diffeomorph (𝓡 2) (𝓡 2) S T ∞, ⇑d = f := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ hE.out
  letI : Nontrivial E := finrank_pos_iff.mp (by rw [hE.out]; decide : 0 < finrank ℝ E)
  haveI : Nonempty S := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr zero_le_one
      |>.to_subtype
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  haveI : ConnectedSpace T := isConnected_iff_connectedSpace.mp (isConnected_sphere
    (one_lt_rank_of_one_lt_finrank (by rw [hF.out]; decide : 1 < finrank ℝ F)) _ zero_le_one)
  have hlocal := localDiffeomorph_of_injective_mfderiv hf hd
  have hcov := isLocalHomeomorph_iff_isCoveringMap.mp hlocal.isLocalHomeomorph
  have hsurj : Function.Surjective f :=
    range_eq_univ.mp (IsClopen.eq_univ
      ⟨(isCompact_range hf.continuous).isClosed, hlocal.isOpen_range⟩ (range_nonempty f))
  have hinj : Function.Injective f := by
    intro x y heq
    obtain ⟨c, ha, hb, hreg, hs, _, _⟩ := exists_shortest_arc x y
    have hc := sphere_curve_contMDiff (c := c) (hreg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    have hf' := hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hloop : f (c 0) = f (c 1) := by rw [ha, hb, heq]
    have hshort : K * roundAngle x y < 2 * π :=
      (mul_le_mul_of_nonneg_left (roundAngle_mem x y).2 hK₀).trans_lt
        (mul_lt_mul_of_pos_right hK pi_pos)
    have havoid := short_loop_avoids_antipode (hf'.comp hc)
      (image_speed hf' hdf hc hs) hshort hloop
    let C : C(I, S) := ⟨fun t ↦ c t, hc.continuous.comp continuous_subtype_val⟩
    have hC : ∀ t, f (C t) ∈ (stereographic' 2 (-f (c 0))).source := by
      intro t
      rw [stereographic'_source]
      exact havoid t
    have h := lift_chart_loop hcov C _ (stereographic'_target _) hC hloop
    exact ha.symm.trans (h.trans hb)
  exact ⟨hlocal.diffeomorphOfBijective ⟨hinj, hsurj⟩, rfl⟩

end Curvature.Angular
