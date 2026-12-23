import Curvature.Aggregation.PrefixHeat.PhaseExterior

/-!
# Metric, lapse and normal on the exterior

Step 2 of `st:fd147-3:exterior`. Bounds for the derivatives of `g_t - I₃`, `b - 1` and
`D_xu - ω` through order four give one constant for the derivatives of `g_t`, `g_t⁻¹`, `b`, `b - 1`
and of the components `-bg_t^{-1/2}D_xu` of the normal, in space and in the round angle.
-/

open Set Manifold
open scoped ContDiff Manifold Matrix.Norms.Frobenius RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.PrefixHeat

open Angular (Space Sphere)
open Einstein (Mat)
open Exterior (ScaledPhase)
open Exterior.Phase (smooth_lapse smooth_momentum)
open Exterior.RoundJets (angular length mixed)
open Initial.CapArea (Frame)
open Initial.Continuity (invRoot)
open Mixed (derivs)
open Optical.Buffer (mixed_none)
open Optical.JetProducts (jet)
open Sobolev (MultiIndex axis)

/-- The derivatives of the matrices, the lapse and the normal at one point of the exterior. -/
structure DerivedBounds {Λ Rc S : ℝ} (d : ScaledPhase Λ 1 Rc S) (K t : ℝ) (x : Space) : Prop where
  metric : ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ‖derivs axis γ (fun y => d.g (t,y)) x‖ ≤ K ∧
    ‖derivs axis γ (fun y => (d.g (t,y))⁻¹) x‖ ≤ K
  space : ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ θ : Sphere,
    |derivs axis γ (fun y => Exterior.Phase.lapse d t (y,θ) + 1) x| ≤ K ∧
      |derivs axis γ (fun y => Exterior.Phase.lapse d t (y,θ)) x| ≤ K ∧
      ‖derivs axis γ (fun y => normalForm (invRoot (d.g (t,y))) (Exterior.Phase.lapse d t (y,θ) + 1)
        (Exterior.Phase.momentum d t (y,θ) + θ)) x‖ ≤ K
  angle : ∀ k ≤ 4, ∀ (θ : Sphere) (b : Frame θ),
    length b (angular (fun ν => Exterior.Phase.lapse d t (x,ν) + 1) k θ.val) ≤ K ∧
      length b (angular (fun ν => Exterior.Phase.lapse d t (x,ν)) k θ.val) ≤ K ∧
      length b (angular (fun ν => normalForm (invRoot (d.g (t,x)))
        (Exterior.Phase.lapse d t (x,ν) + 1) (Exterior.Phase.momentum d t (x,ν) + ν)) k θ.val) ≤ K

set_option backward.isDefEq.respectTransparency false in
/-- One constant for all of these derivatives, chosen after the ellipticity and the bounds `M` and
`L` of the given derivatives and before the fields, the time and the point. -/
theorem exists_derived_bounds {Λ M L : ℝ} (hΛ : 1 ≤ Λ) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {Rc S : ℝ} (d : ScaledPhase Λ 1 Rc S) {t : ℝ}, t ∈ Icc 0 S → ∀ {x : Space},
      (∀ (θ : Sphere) (b : Frame θ) (γ : MultiIndex 3) (k : ℕ), ∑ i, γ i + k ≤ 4 →
        length b (mixed (Exterior.Phase.lapse d t) γ k x θ) ≤ M ∧
          length b (mixed (Exterior.Phase.momentum d t) γ k x θ) ≤ M) →
      (∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ‖derivs axis γ (fun y => d.g (t,y) - 1) x‖ ≤ L) →
        DerivedBounds d K t x := by
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ fun _ : Sphere => (1:ℝ) := contMDiff_const
  have hi : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ fun ν : Sphere => ν.val := contMDiff_coe_sphere (n := 2)
  obtain ⟨M₁,hM₁,h₁⟩ := exists_jet_bound hc 4
  obtain ⟨M₂,hM₂,h₂⟩ := exists_jet_bound hi 4
  let o : ℝ := ‖(1 : Mat 3)‖ + 1
  have ho : 1 ≤ o := le_add_of_nonneg_left (norm_nonneg _)
  have hL' : (1:ℝ) ≤ 2^4 * L + o := by linarith
  obtain ⟨B,hB₀,hB⟩ := exists_matrix_jets 4 hΛ hL'
  let a : ℝ := 2^4 * M + 1
  let r : ℝ := 2^4 * (M + (M₁ + M₂))
  let T : ℝ := ‖components‖
  have hT : 0 ≤ T := norm_nonneg components
  have ha : 0 ≤ a := by positivity
  have hr : 0 ≤ r := by positivity
  let N₁ : ℝ := 2^4 * a * (2^4 * T * B * a)
  let N₂ : ℝ := 4^4 * (T * B * r * r)
  have hN₁ : 0 ≤ N₁ := by positivity
  have hN₂ : 0 ≤ N₂ := by positivity
  refine ⟨1 + (2^4 * L + o) + B + a + M + r + N₁ + N₂,by linarith,
    fun {Rc S} d {t} ht {x} h hg => ?_⟩
  set K := 1 + (2^4 * L + o) + B + a + M + r + N₁ + N₂
  have hsl := smooth_lapse d ht
  have hsm := smooth_momentum d ht
  have hs1 : ContDiff ℝ ∞ fun y => d.g (t,y) := d.smooth_g.spatial ht
  have hs2 : ContDiff ℝ ∞ fun y => d.g (t,y) - 1 := hs1.sub contDiff_const
  -- the matrices
  have hj : jet 4 (fun y => d.g (t,y)) x ≤ 2^4 * L + o := by
    have h3 := jet_add_le hs2 (contDiff_const (c := (1 : Mat 3))) 4 x
    rw [Exterior.SymbolJets.constant] at h3
    have h4 : ‖(1 : Mat 3)‖ ≤ o := le_add_of_nonneg_right zero_le_one
    have h5 := jet_le_partials hs2 hL hg
    simp only [sub_add_cancel] at h3
    exact h3.trans (add_le_add h5 h4)
  obtain ⟨⟨hs3,hs4⟩,h6⟩ := hB hs1 (fun y => d.symmetric t ht y) fun y => d.metric t ht y
  obtain ⟨h7,h8⟩ := h6 x hj
  -- the lapse and the momentum in space
  have hla (θ : Sphere) : ContDiff ℝ ∞ fun y => Exterior.Phase.lapse d t (y,θ) :=
    joint_space hsl θ
  have hma (θ : Sphere) : ContDiff ℝ ∞ fun y => Exterior.Phase.momentum d t (y,θ) :=
    joint_space hsm θ
  have hl' (θ : Sphere) (γ : MultiIndex 3) (hγ : ∑ i, γ i ≤ 4) :
      ‖derivs axis γ (fun y => Exterior.Phase.lapse d t (y,θ)) x‖ ≤ M := by
    let b := Optical.PhaseSlab.planeBasis θ
    rw [← spatial_length hsl x b γ]
    exact (h θ b γ 0 (by simpa using hγ)).1
  have hm' (θ : Sphere) (γ : MultiIndex 3) (hγ : ∑ i, γ i ≤ 4) :
      ‖derivs axis γ (fun y => Exterior.Phase.momentum d t (y,θ)) x‖ ≤ M := by
    let b := Optical.PhaseSlab.planeBasis θ
    rw [← spatial_length hsm x b γ]
    exact (h θ b γ 0 (by simpa using hγ)).2
  have hjl (θ : Sphere) : jet 4 (fun y => Exterior.Phase.lapse d t (y,θ) + 1) x ≤ a := by
    refine (jet_add_le (hla θ) contDiff_const 4 x).trans (add_le_add
      (jet_le_partials (hla θ) hM (hl' θ)) ?_)
    rw [Exterior.SymbolJets.constant,norm_one]
  have hjm (θ : Sphere) : jet 4 (fun y => Exterior.Phase.momentum d t (y,θ) + θ) x ≤ a := by
    refine (jet_add_le (hma θ) contDiff_const 4 x).trans (add_le_add
      (jet_le_partials (hma θ) hM (hm' θ)) ?_)
    rw [Exterior.SymbolJets.constant,norm_eq_of_mem_sphere θ]
  -- the round jets
  have hlr (θ : Sphere) (b : Frame θ) (k : ℕ) (hk : k ≤ 4) :
      length b (angular (fun ν => Exterior.Phase.lapse d t (x,ν)) k θ.val) ≤ M := by
    have h9 := (h θ b 0 k (by simpa using hk)).1
    rwa [mixed_none] at h9
  have hmr (θ : Sphere) (b : Frame θ) (k : ℕ) (hk : k ≤ 4) :
      length b (angular (fun ν => Exterior.Phase.momentum d t (x,ν)) k θ.val) ≤ M := by
    have h9 := (h θ b 0 k (by simpa using hk)).2
    rwa [mixed_none] at h9
  have hp (k : ℕ) (hk : k ≤ 4) : (2:ℝ)^k ≤ 2^4 := pow_le_pow_right₀ one_le_two hk
  have hz {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Sphere → F) {θ : Sphere}
      (b : Frame θ) (k : ℕ) : 0 ≤ length b (angular f k θ.val) := Real.sqrt_nonneg _
  have hl1 (θ : Sphere) (b : Frame θ) (k : ℕ) (hk : k ≤ 4) :
      length b (angular (fun ν => Exterior.Phase.lapse d t (x,ν) + 1) k θ.val) ≤ r := by
    refine (sum_length (joint_angle hsl x) hc b k).trans (mul_le_mul (hp k hk)
      (add_le_add (hlr θ b k hk) ((h₁ k hk θ b).trans (le_add_of_nonneg_right hM₂)))
        (add_nonneg (hz _ b k) (hz _ b k)) (by positivity))
  have hm1 (θ : Sphere) (b : Frame θ) (k : ℕ) (hk : k ≤ 4) :
      length b (angular (fun ν => Exterior.Phase.momentum d t (x,ν) + ν) k θ.val) ≤ r := by
    refine (sum_length (joint_angle hsm x) hi b k).trans (mul_le_mul (hp k hk)
      (add_le_add (hmr θ b k hk) ((h₂ k hk θ b).trans (le_add_of_nonneg_left hM₁)))
        (add_nonneg (hz _ b k) (hz _ b k)) (by positivity))
  refine ⟨fun γ hγ => ⟨?_,?_⟩,fun γ hγ θ => ⟨?_,?_,?_⟩,fun k hk θ b => ⟨?_,?_,?_⟩⟩
  · exact ((partial_le_jet hs1 γ hγ).trans hj).trans (by linarith)
  · exact ((partial_le_jet hs3 γ hγ).trans h7).trans (by linarith)
  · exact ((partial_le_jet ((hla θ).add contDiff_const) γ hγ).trans (hjl θ)).trans
      (by linarith)
  · exact (hl' θ γ hγ).trans (by linarith)
  · have hs5 : ContDiff ℝ ∞ fun y => Exterior.Phase.lapse d t (y,θ) + 1 :=
      (hla θ).add contDiff_const
    have hs6 : ContDiff ℝ ∞ fun y => Exterior.Phase.momentum d t (y,θ) + θ :=
      (hma θ).add contDiff_const
    refine ((partial_le_jet (normalForm_smooth hs4 hs5 hs6) γ hγ).trans
      ((normalForm_jet hs4 hs5 hs6 4 x).trans (?_ : _ ≤ N₁))).trans (by linarith)
    have h10 : 0 ≤ jet 4 (fun y => Exterior.Phase.lapse d t (y,θ) + 1) x :=
      Optical.JetProducts.nonneg
    have h11 : 0 ≤ jet 4 (fun y => Exterior.Phase.momentum d t (y,θ) + θ) x :=
      Optical.JetProducts.nonneg
    have h12 : 0 ≤ jet 4 (fun y => invRoot (d.g (t,y))) x := Optical.JetProducts.nonneg
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hjl θ) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left h8 (by positivity)) (hjm θ) h11 (by positivity))
        (by positivity) (by positivity)
  · exact (hl1 θ b k hk).trans (by linarith)
  · exact (hlr θ b k hk).trans (by linarith)
  · have h9 : ‖invRoot (d.g (t,x))‖ ≤ B :=
      (Optical.JetProducts.value (u := fun y => invRoot (d.g (t,y)))).trans h8
    refine ((normalForm_length (invRoot (d.g (t,x))) ((joint_angle hsl x).add hc)
      ((joint_angle hsm x).add hi) b (fun j hj => hl1 θ b j (hj.trans hk))
        fun j hj => hm1 θ b j (hj.trans hk)).trans (?_ : _ ≤ N₂)).trans (by linarith)
    refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hk) ?_ (mul_nonneg (mul_nonneg
      (mul_nonneg hT (norm_nonneg _)) hr) hr) (by positivity)
    have h10 : T * ‖invRoot (d.g (t,x))‖ ≤ T * B := mul_le_mul_of_nonneg_left h9 hT
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 hr) hr

end Curvature.Aggregation.PrefixHeat
