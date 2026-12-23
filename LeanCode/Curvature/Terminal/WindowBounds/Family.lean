import Curvature.Coulomb.Window.Inclusions.Paths
import Curvature.Terminal.WindowBounds.Classes
import Curvature.Terminal.WindowBounds.Expressions

/-!
# The coefficient norms and their family of windows

For `st:fm198-1:coordinate-curvature`. The size of order N is the sum of the norms of `g,g⁻¹,n,n⁻¹`
in `C^r(I;C_b^m)` and of `D_xg,D_xn,k` in `C^r(I;H^m(dx))` over all `r,m ≤ N`. The sizes of all
orders are finite exactly for the coefficient paths of the lemma. All windows with such coefficients
form one family, whose fields satisfy the hypotheses of the polynomial expressions, also with k
replaced by `nk`. The gradient of `log n` is controlled as well.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Terminal

open Bel (ChartPoint)
open Coulomb (Mat₃)
open Harmonic (X)
open LowReference
open Sobolev (classicalGradient)

/-- A controlled field has controlled norms in `L^p(dx)`, `2 ≤ p ≤ ∞`, uniformly on the window. -/
theorem Windows.TameH.lebesgue {ι : Type*} {w : Windows ι} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {f : ι → ChartPoint → V} (h : w.TameH f)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) : w.Controlled fun i =>
      ⨆ t ∈ Icc (w.left i) (w.right i), eLpNorm (fun x : X => f i (t,x)) p volume := by
  obtain ⟨C,hC⟩ := timeNorm_linear (Coulomb.Window.Inclusions.toPower V p hp) 0
  refine (h.bound 0 2).scale ⟨C,fun i => iSup₂_le fun t ht => ?_⟩
  obtain ⟨F,hF,he⟩ := Windows.sobolev_order (h.mem i) 0 2
  rw [sobolevNorm_eq hF he]
  refine le_trans ?_ (hC (w.lt i) hF)
  have h₀ := le_timeNorm (y := fun t => Coulomb.Window.Inclusions.toPower V p hp (F t))
    (le_refl 0) ht
  rw [iteratedDerivWithin_zero,Lp.enorm_def] at h₀
  exact (eLpNorm_congr_ae ((Coulomb.Window.Inclusions.toPower_ae p hp (F t)).trans
    (he t ht))).ge.trans h₀

/-- A controlled field has a controlled supremum over the window. -/
theorem Windows.TameC.supremum {ι : Type*} {w : Windows ι} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : ι → ChartPoint → V} (h : w.TameC f) : w.Controlled fun i =>
      ⨆ z ∈ window (w.left i) (w.right i), ‖f i z‖ₑ := by
  refine (h.bound 0 0).of_le fun i => iSup₂_le fun z hz => ?_
  obtain ⟨F,hF,he⟩ := Windows.bounded_order (h.mem i) 0 0
  rw [boundedNorm_eq hF he,show f i z = Connection.Buffer.Cb.field (F z.1) z.2 from
    (congrFun (he z.1 hz.1) z.2).symm]
  have h₀ := le_timeNorm (y := F) (le_refl 0) hz.1
  rw [iteratedDerivWithin_zero] at h₀
  refine le_trans ?_ h₀
  rw [← ofReal_norm,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Connection.Buffer.Cb.norm_le _ _)

namespace WindowBounds

section Size

private theorem le_square (u : ℕ → ℕ → ℝ≥0∞) (r m : ℕ) :
    u r m ≤ ∑ r' ∈ Finset.range (max r m + 1), ∑ m' ∈ Finset.range (max r m + 1), u r' m' :=
  (Finset.single_le_sum (f := u r) (fun _ _ => zero_le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right r m)))).trans
      (Finset.single_le_sum (f := fun r' => ∑ m' ∈ Finset.range (max r m + 1), u r' m')
        (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left r m))))

variable (a b : ℝ) (g : ℝ → X → Mat₃) (n : ℝ → X → ℝ) (k : ℝ → X → Mat₃)

/-- The sum of the seven coefficient norms with time order r and spatial order m. -/
def coefficientNorm (r m : ℕ) : ℝ≥0∞ :=
  (boundedNorm a b r m g + boundedNorm a b r m (fun t x => (g t x)⁻¹) + boundedNorm a b r m n +
    boundedNorm a b r m fun t x => (n t x)⁻¹) +
  (sobolevNorm a b r m (fun t => classicalGradient (g t)) +
    sobolevNorm a b r m (fun t => classicalGradient (n t)) + sobolevNorm a b r m k)

/-- The sum of the coefficient norms over all orders at most N. -/
def coefficientSize (N : ℕ) : ℝ≥0∞ :=
  ∑ r ∈ Finset.range (N+1), ∑ m ∈ Finset.range (N+1), coefficientNorm a b g n k r m

theorem size_mono : Monotone (coefficientSize a b g n k) := fun N N' h => by
  have hs : Finset.range (N+1) ⊆ Finset.range (N'+1) :=
    Finset.range_subset_range.mpr (Nat.succ_le_succ h)
  exact (Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset hs).trans
    (Finset.sum_le_sum_of_subset hs)

theorem norm_le_size (r m : ℕ) :
    coefficientNorm a b g n k r m ≤ coefficientSize a b g n k (max r m) :=
  le_square (coefficientNorm a b g n k) r m

variable {a b g n k}

/-- The coefficient paths of the lemma are those with finite sizes of every order. -/
theorem size_finite (hab : a < b) :
    (∀ N, coefficientSize a b g n k N < ⊤) ↔ CoefficientPaths a b g n k := by
  have hN : (∀ N, coefficientSize a b g n k N < ⊤) ↔ ∀ r m, coefficientNorm a b g n k r m < ⊤ :=
    ⟨fun h r m => (norm_le_size a b g n k r m).trans_lt (h _),fun h N =>
      ENNReal.sum_lt_top.mpr fun r _ => ENNReal.sum_lt_top.mpr fun m _ => h r m⟩
  rw [hN]
  simp only [coefficientNorm,ENNReal.add_lt_top,boundedNorm_finite hab,sobolevNorm_finite hab]
  constructor
  · intro h
    exact ⟨fun m => (boundedPath_orders hab).mpr fun r => (h r m).1.1.1.1,
      fun m => (boundedPath_orders hab).mpr fun r => (h r m).1.1.1.2,
      fun m => (boundedPath_orders hab).mpr fun r => (h r m).1.1.2,
      fun m => (boundedPath_orders hab).mpr fun r => (h r m).1.2,
      fun m => (sobolevPath_orders hab).mpr fun r => (h r m).2.1.1,
      fun m => (sobolevPath_orders hab).mpr fun r => (h r m).2.1.2,
      fun m => (sobolevPath_orders hab).mpr fun r => (h r m).2.2⟩
  · intro h r m
    exact ⟨⟨⟨⟨(boundedPath_orders hab).mp (h.bounded_metric m) r,
      (boundedPath_orders hab).mp (h.bounded_inverse m) r⟩,
      (boundedPath_orders hab).mp (h.bounded_lapse m) r⟩,
      (boundedPath_orders hab).mp (h.bounded_reciprocal m) r⟩,
      ⟨(sobolevPath_orders hab).mp (h.metric_path m) r,
      (sobolevPath_orders hab).mp (h.lapse_path m) r⟩,
      (sobolevPath_orders hab).mp (h.second_path m) r⟩

end Size

/-- Coefficient arrays with the paths of the lemma on a compact window of positive length. -/
structure ArrayData where
  a : ℝ
  b : ℝ
  g : ℝ → X → Mat₃
  n : ℝ → X → ℝ
  k : ℝ → X → Mat₃
  lt : a < b
  paths : CoefficientPaths a b g n k
  positive : ∀ t ∈ Icc a b, ∀ x, (g t x).PosDef
  lapse_pos : ∀ t ∈ Icc a b, ∀ x, 0 < n t x
  continuous : ∀ t ∈ Icc a b, Continuous (k t)

/-- The family of all windows. -/
def windows : Windows ArrayData where
  left i := i.a
  right i := i.b
  lt i := i.lt
  size N i := coefficientSize i.a i.b i.g i.n i.k N
  mono i := size_mono i.a i.b i.g i.n i.k

theorem controlled_norm (r m : ℕ) {q : ArrayData → ℝ≥0∞}
    (h : ∀ i, q i ≤ coefficientNorm i.a i.b i.g i.n i.k r m) : windows.Controlled q :=
  ⟨max r m,fun K => ⟨K,fun i hi => (h i).trans ((norm_le_size _ _ _ _ _ r m).trans hi)⟩⟩

theorem metric_tame : windows.TameC fun i z => i.g z.1 z.2 where
  mem i := ClassC.of_paths i.lt i.paths.bounded_metric
  bound r m := controlled_norm r m fun _ =>
    le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))

theorem inverse_tame : windows.TameC fun i z => (i.g z.1 z.2)⁻¹ where
  mem i := ClassC.of_paths i.lt i.paths.bounded_inverse
  bound r m := controlled_norm r m fun _ =>
    le_add_right (le_add_right (le_add_right (le_add_left le_rfl)))

theorem lapse_tame : windows.TameC fun i z => i.n z.1 z.2 where
  mem i := ClassC.of_paths i.lt i.paths.bounded_lapse
  bound r m := controlled_norm r m fun _ => le_add_right (le_add_right (le_add_left le_rfl))

theorem reciprocal_tame : windows.TameC fun i z => (i.n z.1 z.2)⁻¹ where
  mem i := ClassC.of_paths i.lt i.paths.bounded_reciprocal
  bound r m := controlled_norm r m fun _ => le_add_right (le_add_left le_rfl)

theorem metric_gradient : windows.TameH fun i => spaceGradient fun z => i.g z.1 z.2 where
  mem i := ⟨smooth_gradient i.lt (metric_tame.mem i).smooth,i.paths.metric_path⟩
  bound r m := controlled_norm r m fun _ => le_add_left (le_add_right (le_add_right le_rfl))

theorem lapse_gradient : windows.TameH fun i => spaceGradient fun z => i.n z.1 z.2 where
  mem i := ⟨smooth_gradient i.lt (lapse_tame.mem i).smooth,i.paths.lapse_path⟩
  bound r m := controlled_norm r m fun _ => le_add_left (le_add_right (le_add_left le_rfl))

theorem second_tame : windows.TameH fun i z => i.k z.1 z.2 where
  mem i := ⟨(ClassC.of_paths i.lt fun m => (i.paths.second_path (m+2)).bounded i.continuous).smooth,
    i.paths.second_path⟩
  bound r m := controlled_norm r m fun _ => le_add_left (le_add_left le_rfl)

end WindowBounds
end Curvature.Terminal
