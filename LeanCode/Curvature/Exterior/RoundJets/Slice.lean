import Curvature.Exterior.RoundJets.Bound

/-!
# Cartesian partials of a round tensor

The norm in `st:fd094-2:round-jets` is the square sum over an
orthonormal frame of the tangent plane. In particular no Cartesian
derivatives of a moving angular frame enter.
-/

open Filter Metric Set Manifold
open scoped ContDiff Manifold Real Topology
noncomputable section

namespace Curvature.Exterior.RoundJets

open Angular (Sphere Space ChartPlane)
open Initial.Cap.Outer (Pair lift smooth_radial)
open Initial.CapArea (Frame)
open Optical.JetProducts (jet jet_le nonneg term)
open Sobolev (MultiIndex coordinateDirections directional)
open Graph.JetBound (finite)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {E D G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {j m : ℕ} {F : Space × Sphere → E} {s : Set D} {O : Set Space} {Y : Space}
    {p : Sphere} {x : G}

theorem restrict_jet {f : D → E} (ho : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (L : G →L[ℝ] D) (hl : ‖L‖ ≤ 1) (hx : L x ∈ s) (m : ℕ) :
    jet m (f ∘ L) x ≤ jet m f (L x) := by
  have ht := ho.preimage L.continuous
  refine jet_le fun k hk => ?_
  have he := L.iteratedFDerivWithin_comp_right hf ho.uniqueDiffOn ht.uniqueDiffOn hx (finite k)
  rw [iteratedFDerivWithin_of_isOpen _ ht hx,iteratedFDerivWithin_of_isOpen _ ho hx] at he
  rw [he]
  refine ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ?_)).trans (term hk)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hl)

/-- Chart derivative bounds also hold with all joint directions. -/
theorem project_jet {f : ChartPlane → E} (hf : ContDiffOn ℝ ∞ f (ball 0 1))
    {w : W} (hw : w.snd ∈ U) (m : ℕ) :
    jet m (fun u : W => f u.snd) w ≤ jet m f w.snd := by
  refine restrict_jet isOpen_ball hf (WithLp.sndL 2 ℝ Space ChartPlane) ?_ (inside hw) m
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (WithLp.norm_snd_le _ u).trans_eq (one_mul _).symm

theorem position_jets (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ c : Index, ∀ w : W, w.snd ∈ U →
      jet m (fun u : W => position c u.snd) w ≤ B := by
  obtain ⟨B,hB,h⟩ := chart_jets m
  exact ⟨B,hB,fun c w hw => (project_jet (Initial.Local.Rotation.inverse_smooth c)
    hw m).trans (h c w.snd hw)⟩

theorem position_first (c : Index) {w : W} (hw : w.snd ∈ U) :
    ‖fderiv ℝ (fun u : W => position c u.snd) w‖ ≤ 2 := by
  have hd := ((Initial.Local.Rotation.inverse_smooth c).contDiffAt
    (isOpen_ball.mem_nhds (inside hw))).differentiableAt (by simp)
  have he := (HasFDerivAt.comp (f := WithLp.sndL 2 ℝ Space ChartPlane)
    (g := position c) w hd.hasFDerivAt (WithLp.sndL 2 ℝ Space ChartPlane).hasFDerivAt).fderiv
  rw [show (fun u : W => position c u.snd) = position c ∘ WithLp.sndL 2 ℝ Space ChartPlane
    from rfl,he]
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (derivative_le c hw))
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (WithLp.norm_snd_le _ u).trans_eq (one_mul _).symm

theorem slice_jet {A : Pair → E} (ho : IsOpen O)
    (ha : ContDiffOn ℝ ∞ A (O ×ˢ ({0} : Set Space)ᶜ)) (hy : Y ∈ O) (p : Sphere) (m : ℕ) :
    jet m (fun y => A (y,p.val)) Y ≤ jet m A (Y,p.val) := by
  let a := ((0:Space),p.val)
  let t := (fun x => a + x) ⁻¹' (O ×ˢ ({0} : Set Space)ᶜ)
  let L := ContinuousLinearMap.inl ℝ Space Space
  have ht : IsOpen t :=
    (ho.prod isClosed_singleton.isOpen_compl).preimage (continuous_const.add continuous_id)
  have hf : ContDiffOn ℝ ∞ (fun x => A (a+x)) t :=
    ha.comp (contDiffOn_const.add contDiffOn_id) fun _ hx => hx
  have he (y : Space) : a + L y = (y,p.val) := by simp [a,L]
  have hx : L Y ∈ t := by
    change a + L Y ∈ O ×ˢ ({0} : Set Space)ᶜ
    rw [he]
    exact ⟨hy,ne_zero_of_mem_unit_sphere p⟩
  have hl : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp [L,Prod.norm_def]
  have h := restrict_jet ht hf L hl hx m
  rw [translate_jet,he] at h
  simpa only [Function.comp_def,he] using h

/-- Differentiate spatially after taking the angular covariant derivatives. -/
def mixed (F : Space × Sphere → E) (γ : MultiIndex 3) (j : ℕ) (Y : Space) (p : Sphere) :
    Tensor E j :=
  directional (coordinateDirections γ) (fun y => joint F j (y,p.val)) Y

theorem cartesian_bound {A : Space → E} (ho : IsOpen O) (ha : ContDiffOn ℝ ∞ A O)
    (hy : Y ∈ O) (γ : MultiIndex 3) :
    ‖directional (coordinateDirections γ) A Y‖ ≤ jet (∑ i, γ i) A Y := by
  let v := coordinateDirections γ
  have he := Sobolev.directional_eq_iteratedFDeriv ho (ha.of_le (finite v.length))
    le_rfl v.get hy
  rw [List.ofFn_get] at he
  have hu : ∀ i, ‖v.get i‖ = 1 := by
    intro i
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp (v.get_mem i)
    rw [(List.mem_replicate.mp hk).2]
    exact Sobolev.norm_axis k
  rw [he]
  have h := (iteratedFDeriv ℝ v.length A Y).le_opNorm v.get
  simp only [hu,Finset.prod_const_one,mul_one] at h
  exact h.trans (term (by simp [v]))

theorem mixed_bound (ho : IsOpen O) (hf : ContDiffOn ℝ ∞ (lift F) (O ×ˢ ({0} : Set Space)ᶜ))
    (hy : Y ∈ O) (γ : MultiIndex 3) (j : ℕ) (p : Sphere) :
    ‖mixed F γ j Y p‖ ≤ jet (∑ i, γ i) (joint F j) (Y,p.val) := by
  have hj := joint_smooth (ho.prod isClosed_singleton.isOpen_compl) hf j
  have hh : ContDiffOn ℝ ∞ (fun y => joint F j (y,p.val)) O :=
    hj.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ h => ⟨h,ne_zero_of_mem_unit_sphere p⟩
  exact (cartesian_bound ho hh hy γ).trans (slice_jet ho hj hy p _)

/-- Euclidean length on the output and round square sum over angular slots. -/
def length (b : Frame p) (T : Tensor E j) :=
  √(∑ a : Fin j → Fin 2, ‖T (fun i => (b (a i)).val)‖^2)

theorem length_le (b : Frame p) (T : Tensor E j) :
    length b T ≤ √((2:ℝ)^j) * ‖T‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have hh (a : Fin j → Fin 2) : ‖T (fun i => (b (a i)).val)‖ ≤ ‖T‖ := by
    refine T.unit_le_opNorm (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i => ?_)
    exact (b.norm_eq_one _).le
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using Finset.sum_le_sum (s := Finset.univ)
      fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hh a) 2

end Curvature.Exterior.RoundJets
