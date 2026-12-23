import Curvature.Calculus.Interval
import Curvature.Coulomb.Data.ConnectionBounds
import Curvature.Coulomb.Data.ConnectionVariation
import Curvature.Coulomb.Data.FixedEnergy
import Curvature.Coulomb.Window.Growth

/-!
# Growth of the connection along Fermi transport

For `st:coulomb:classical-buffer:estimate`. The norms of `Γ` and `∇Γ` on the leaves are the norms of
two curves of class `C¹` in fixed Hilbert spaces. The bounds for the transport equation and for the
commutator give `‖q₁'‖ + ‖q₂'‖ ≤ C (1 + N)` for the sum `N` of the two norms.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Buffer

open BufferData
open Harmonic (X volumeMeasure)
open Optical
open Optical.NormalData (Event)
open Sobolev (classicalGradient)
open Window (BoundedPath SobolevPath)

local notation "I" => 𝓘(ℝ, X)

/-! ### Two curves in fixed spaces -/

section Curves

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem norm_increment {q : ℝ → F} {s b : ℝ} (hs : s < b) (h : ContDiffOn ℝ 1 q (Icc s b))
    {t : ℝ} (ht : t ∈ Icc s b) :
    ‖q t‖ ≤ ‖q s‖ + ∫ u in s..t, ‖derivWithin q (Icc s b) u‖ := by
  have h₁ := Time.interval_increment_derivWithin hs h (left_mem_Icc.mpr hs.le) ht
  have h₂ : EqOn ((Icc s b).indicator (derivWithin q (Icc s b))) (derivWithin q (Icc s b))
      (uIcc s t) := by
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    have hu' : u ∈ Icc s b := ⟨hu.1,hu.2.trans ht.2⟩
    exact indicator_of_mem hu' (derivWithin q (Icc s b))
  rw [intervalIntegral.integral_congr h₂] at h₁
  have h₃ := intervalIntegral.norm_integral_le_integral_norm (f := derivWithin q (Icc s b))
    (μ := volume) ht.1
  rw [← h₁] at h₃
  have h₄ := norm_add_le (q s) (q t - q s)
  rw [add_sub_cancel] at h₄
  linarith

/-- The integral inequality for the sum of the norms of two curves of class `C¹`. -/
theorem curves_growth {q₁ : ℝ → F} {q₂ : ℝ → G} {s b C : ℝ} {N : ℝ → ℝ} (hs : s < b)
    (h₁ : ContDiffOn ℝ 1 q₁ (Icc s b)) (h₂ : ContDiffOn ℝ 1 q₂ (Icc s b))
    (hN : ∀ t ∈ Icc s b, N t = ‖q₁ t‖ + ‖q₂ t‖)
    (hd : ∀ t ∈ Icc s b, ‖derivWithin q₁ (Icc s b) t‖ + ‖derivWithin q₂ (Icc s b) t‖ ≤
      C * (1 + N t)) :
    ContinuousOn N (Icc s b) ∧
      ∀ t ∈ Icc s b, N t ≤ N s + C * ∫ u in s..t, (1 + N u) := by
  have hc : ContinuousOn N (Icc s b) :=
    (h₁.continuousOn.norm.add h₂.continuousOn.norm).congr hN
  refine ⟨hc,fun t ht => ?_⟩
  have hu := uniqueDiffOn_Icc hs
  have hi {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s b)) : IntervalIntegrable f volume s t :=
    (hf.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
  have i₁ := hi (h₁.continuousOn_derivWithin hu le_rfl).norm
  have i₂ := hi (h₂.continuousOn_derivWithin hu le_rfl).norm
  have i₃ : IntervalIntegrable (fun u => C * (1 + N u)) volume s t :=
    hi (continuousOn_const.mul (continuousOn_const.add hc))
  have h₃ := intervalIntegral.integral_mono_on ht.1 (i₁.add i₂) i₃ fun u hu =>
    hd u ⟨hu.1,hu.2.trans ht.2⟩
  rw [intervalIntegral.integral_add i₁ i₂,intervalIntegral.integral_const_mul] at h₃
  have h₄ := norm_increment hs h₁ ht
  have h₅ := norm_increment hs h₂ ht
  rw [hN t ht,hN s (left_mem_Icc.mpr hs.le)]
  linarith

end Curves

/-! ### The norm of the connection on the leaves -/

/-- The constant `20(1+C_S)(1+H)³`. -/
def transportCost (C_S H : ℝ) : ℝ := 20 * (1 + C_S) * (1 + H) ^ 3

variable {s b c l C_S H : ℝ} {B : BufferData s b c l C_S H} {E : Fin 3 → Event → X}

open Classical in
/-- The norm `N(t) = ‖Γ(t)‖₂ + ‖∇Γ(t)‖₂` of the connection `Γ_{ab}(X) = g(∇_X E_b,E_a)` for the
metric and the measure of the leaf at time t, and zero outside `[s,b]`. -/
def connectionNorm (B : BufferData s b c l C_S H) (E : Fin 3 → Event → X) (t : ℝ) : ℝ :=
  if ht : t ∈ Icc s b then
    let hg := Leaf.riemannian B.space (B.time ht)
    let Γ := rotational hg.toSmoothMetric fun i x => E i (t,x)
    normH1 hg Γ (cov hg.toSmoothMetric Γ)
  else 0

theorem connectionNorm_eq {t : ℝ} (ht : t ∈ Icc s b) : connectionNorm B E t =
    (B.leafNorm ht 2 (Leaf.rotation B.space E t)).toReal +
      (B.leafNorm ht 2 (Leaf.covariant B.space (Leaf.rotation B.space E) t)).toReal := by
  have h₁ := Leaf.rotation_eq B.space (B.time ht) E
  have h₂ := Leaf.covariant_eq B.space (Leaf.rotation B.space E) (B.time ht)
  change Leaf.rotation B.space E t = _ at h₁
  change Leaf.covariant B.space (Leaf.rotation B.space E) t =
    cov _ (Leaf.rotation B.space E t) at h₂
  rw [h₂,h₁,connectionNorm,dif_pos ht]
  rfl

/-- The polynomial inequality for the constant. -/
theorem cost_le (hC : 1 ≤ C_S) (hH : 0 ≤ H) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (H + 2 * H^2 + 1 * H * a) + ((H + 8 * H^2 + 2 * H^3 + (2 * H * C_S + 4 * H^2) * (a + d) +
      3 * H * (C_S * d)) + 2 * H * d) ≤ transportCost C_S H * (1 + (a + d)) := by
  have hC₀ : 0 ≤ C_S := zero_le_one.trans hC
  have h : transportCost C_S H * (1 + (a + d)) - ((H + 2 * H^2 + 1 * H * a) + ((H + 8 * H^2 +
      2 * H^3 + (2 * H * C_S + 4 * H^2) * (a + d) + 3 * H * (C_S * d)) + 2 * H * d)) =
      (20 + 58*H + 50*H^2 + 18*H^3 + 20*C_S + 60*C_S*H + 60*C_S*H^2 + 20*C_S*H^3) +
      (20 + 59*H + 56*H^2 + 20*H^3 + 20*C_S + 58*C_S*H + 60*C_S*H^2 + 20*C_S*H^3) * a +
      (20 + 58*H + 56*H^2 + 20*H^3 + 20*C_S + 55*C_S*H + 60*C_S*H^2 + 20*C_S*H^3) * d := by
    rw [transportCost]
    ring
  have h₀ : 0 ≤ (20 + 58*H + 50*H^2 + 18*H^3 + 20*C_S + 60*C_S*H + 60*C_S*H^2 + 20*C_S*H^3) +
      (20 + 59*H + 56*H^2 + 20*H^3 + 20*C_S + 58*C_S*H + 60*C_S*H^2 + 20*C_S*H^3) * a +
      (20 + 58*H + 56*H^2 + 20*H^3 + 20*C_S + 55*C_S*H + 60*C_S*H^2 + 20*C_S*H^3) * d := by
    positivity
  linarith

/-- The bounds of the commutator and of the transport equation, in real numbers. -/
theorem variation_le (hC : 1 ≤ C_S) (hH : 0 ≤ H) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    {v w z : ℝ≥0∞} (hv : v ≤ w + ENNReal.ofReal (3 * H) * z)
    (hw : w ≤ ENNReal.ofReal (H + 8 * H^2 + 2 * H^3) + ENNReal.ofReal (2 * H * C_S + 4 * H^2) *
      (ENNReal.ofReal a + ENNReal.ofReal d))
    (hz : z ≤ ENNReal.ofReal C_S * ENNReal.ofReal d) : v.toReal ≤
      H + 8 * H^2 + 2 * H^3 + (2 * H * C_S + 4 * H^2) * (a + d) + 3 * H * (C_S * d) := by
  have hC₀ : 0 ≤ C_S := zero_le_one.trans hC
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hv.trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := 2 * H * C_S + 4 * H^2) (by positivity),ENNReal.ofReal_add ha hd,
    ENNReal.ofReal_mul (p := 3 * H) (by positivity),ENNReal.ofReal_mul hC₀]
  exact add_le_add hw (mul_le_mul_right hz _)

theorem path_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {r : ℕ} {f : ℝ → X → V} (h : SobolevPath s b ⊤ r f) :
    SobolevPath s b 1 r f := by
  obtain ⟨F,hF,he⟩ := h
  refine ⟨F,?_,he⟩
  rw [Connection.Buffer.Path] at hF ⊢
  split_ifs with hs
  · exact contDiff_const
  · rw [if_neg hs] at hF
    exact hF.of_le (by exact_mod_cast le_top)

/-- The integral inequality for the connection of a Fermi frame on `[s,b]` with `s < b`. -/
theorem connection_growth (h : IsFrame B E) (hE : ∀ i, Leaf.Fermi B.space (Leaf.lift (E i)))
    (hB : ∀ r, BoundedPath s b ⊤ r fun t x => frameArray fun i => E i (t,x))
    (hD : ∀ r, SobolevPath s b ⊤ r fun t => classicalGradient fun x => frameArray fun i =>
      E i (t,x)) :
    ContinuousOn (connectionNorm B E) (Icc s b) ∧ ∀ t ∈ Icc s b, connectionNorm B E t ≤
      connectionNorm B E s + transportCost C_S H * ∫ u in s..t, (1 + connectionNorm B E u) := by
  obtain ⟨p₁,p₂,hL⟩ := B.connection_bounds h.frame hB hD
  have s₁ : SmoothFields (Icc s b) (Leaf.rotation B.space E) := by
    rw [← B.full h.lt]
    exact Leaf.rotation_smooth B.space h.slab
  have s₂ : SmoothFields (Icc s b) (Leaf.covariant B.space (Leaf.rotation B.space E)) := by
    rw [← B.full h.lt]
    exact Leaf.covariant_smooth B.space (Leaf.rotation_smooth B.space h.slab)
  have hM : BoundedPath s b 1 0 fun t x => frameArray fun k => E k (t,x) := by
    obtain ⟨F,hF,he⟩ := hB 0
    refine ⟨F,?_,he⟩
    rw [Connection.Buffer.Path,if_neg h.lt.ne] at hF ⊢
    exact hF.of_le (by exact_mod_cast le_top)
  obtain ⟨q₁,c₁,e₁⟩ := h.fixed_energy hE hM s₁ (path_one (p₁ 0))
  obtain ⟨q₂,c₂,e₂⟩ := h.fixed_energy hE hM s₂ (path_one (p₂ 0))
  refine curves_growth h.lt c₁ c₂ (fun t ht => ?_) fun t ht => ?_
  · rw [connectionNorm_eq ht,(e₁ t ht).2.2.2.1,(e₂ t ht).2.2.2.1]
  · obtain ⟨-,f₁,-,-,d₁⟩ := e₁ t ht
    obtain ⟨-,f₂,-,-,d₂⟩ := e₂ t ht
    have h₆ : B.leafNorm ht 6 (Leaf.rotation B.space E t) ≤ ENNReal.ofReal C_S *
        B.leafNorm ht 2 (Leaf.covariant B.space (Leaf.rotation B.space E) t) := by
      obtain ⟨-,hc,-,-,-,-,-,h₆,-⟩ := hL t ht
      rw [hc]
      exact h₆
    obtain ⟨t₁,t₂⟩ := h.transport_bounds hE ht h₆
    have hv := B.connection_variation h.lt s₁ ht
    have hH := B.H_nonneg
    rw [← ENNReal.ofReal_toReal f₂.ne] at h₆
    rw [← ENNReal.ofReal_toReal f₁.ne,← ENNReal.ofReal_toReal f₂.ne] at t₂
    have b₁ := ENNReal.toReal_le_of_le_ofReal (by positivity) t₁
    have b₂ := variation_le B.one_le_S hH ENNReal.toReal_nonneg ENNReal.toReal_nonneg hv t₂ h₆
    rw [connectionNorm_eq ht]
    refine le_trans ?_ (cost_le B.one_le_S hH ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    refine add_le_add (d₁.trans ?_) (d₂.trans ?_)
    · rw [Nat.cast_one]
      exact add_le_add_left b₁ _
    · rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num]
      exact add_le_add_left b₂ _

end Curvature.Coulomb.Buffer
