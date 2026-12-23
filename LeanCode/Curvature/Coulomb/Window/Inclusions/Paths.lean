import Curvature.Coulomb.Window.Inclusions.Second
import Curvature.Coulomb.Window.PathProducts
import Curvature.Sobolev.Multipliers.Product

/-!
# Paths of classes in the spaces of the framed window

For Lemmas `st:fd007-1:window-source`, `st:fd007-1:gradient-continuity` and
`st:fd007-1:window-metric`. A family of functions is a path of class `Cᵏ` in `W^{r,∞}` or in `L^p`
if it represents such a path of classes. On a singleton interval this is membership alone, exactly
as for the paths in `C_b^r` and `H^r`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Window

open Weighted (JetIndex X degree)
open Connection.Buffer (Cb H Path path_singleton)
open Sobolev.Multipliers (W LInf derivW derivH productInf)

/-- The exponent three of the first derivatives of the coefficients. -/
scoped instance one_le_three : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

variable {a b : ℝ} {k : ℕ∞} {r : ℕ}

section Sums

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}

theorem path_sum (s : Finset ι) {y : ι → ℝ → F} (h : ∀ i ∈ s, Path a b k (y i)) :
    Path a b k fun t => ∑ i ∈ s, y i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using path_const (0 : F) a b
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact path_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem path_pi [Fintype ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℝ (G i)] {y : ∀ i, ℝ → G i} (h : ∀ i, Path a b k (y i)) :
    Path a b k fun t i => y i t := by
  by_cases hab : a = b
  · subst hab
    exact path_singleton _ _ _
  · rw [Connection.Buffer.Path, if_neg hab]
    exact contDiffOn_pi.mpr fun i => by simpa only [Connection.Buffer.Path, if_neg hab] using h i

theorem path_mono {l : ℕ∞} (hl : l ≤ k) {y : ℝ → F} (h : Path a b k y) : Path a b l y := by
  by_cases hab : a = b
  · subst hab
    exact path_singleton _ _ _
  · rw [Connection.Buffer.Path, if_neg hab] at h ⊢
    exact h.of_le (mod_cast hl)

end Sums

section Multipliers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The functions `f t` on `ℝ³` represent a path of class `Cᵏ` in `W^{r,∞}`. -/
def MultiplierPath (a b : ℝ) (k : ℕ∞) (r : ℕ) (f : ℝ → X → V) : Prop :=
  ∃ F : ℝ → W r V, Path a b k F ∧ ∀ t ∈ Icc a b, W.value r (F t) =ᵐ[volume] f t

/-- Bounded classical derivatives give the weak ones, by a bounded linear map. -/
theorem BoundedPath.toMultiplier {f : ℝ → X → V} (h : BoundedPath a b k r f) :
    MultiplierPath a b k r f := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨fun t => W.ofCb r (F t), path_linear hF _, fun t ht => h t ht ▸ W.value_ofCb (F t)⟩

theorem MultiplierPath.congr {f g : ℝ → X → V} (h : MultiplierPath a b k r f)
    (he : ∀ t ∈ Icc a b, f t =ᵐ[volume] g t) : MultiplierPath a b k r g := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨F, hF, fun t ht => (h t ht).trans (he t ht)⟩

end Multipliers

section Lebesgue

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The functions `f t` on `ℝ³` represent a path of class `Cᵏ` in `L^p`. -/
def LebesguePath (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) (k : ℕ∞) (f : ℝ → X → V) : Prop :=
  ∃ F : ℝ → Lp V p (volume : Measure X), Path a b k F ∧ ∀ t ∈ Icc a b, F t =ᵐ[volume] f t

theorem LebesguePath.congr {f g : ℝ → X → V} (h : LebesguePath p a b k f)
    (he : ∀ t ∈ Icc a b, f t =ᵐ[volume] g t) : LebesguePath p a b k g := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨F, hF, fun t ht => (h t ht).trans (he t ht)⟩

theorem LebesguePath.memLp {f : ℝ → X → V} (h : LebesguePath p a b k f) {t : ℝ}
    (ht : t ∈ Icc a b) : MemLp (f t) p volume := by
  obtain ⟨F, -, h⟩ := h
  exact (memLp_congr_ae (h t ht)).mp (Lp.memLp (F t))

theorem lebesguePath_singleton {f : ℝ → X → V} (h : MemLp (f a) p volume) :
    LebesguePath p a a k f := by
  refine ⟨fun _ => h.toLp (f a), path_singleton _ _ _, fun t ht => ?_⟩
  obtain rfl : t = a := le_antisymm ht.2 ht.1
  exact h.coeFn_toLp

theorem LebesguePath.add {f g : ℝ → X → V} (hf : LebesguePath p a b k f)
    (hg : LebesguePath p a b k g) : LebesguePath p a b k fun t x => f t x + g t x := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨fun t => F t + G t, path_add hF hG, fun t ht => ?_⟩
  filter_upwards [hf t ht, hg t ht, Lp.coeFn_add (F t) (G t)] with x h₁ h₂ h
  rw [h, Pi.add_apply, h₁, h₂]

theorem lebesguePath_zero : LebesguePath p a b k fun _ (_ : X) => (0 : V) :=
  ⟨fun _ => 0, path_const _ _ _, fun _ _ => Lp.coeFn_zero V p volume⟩

theorem LebesguePath.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → X → V}
    (h : ∀ i ∈ s, LebesguePath p a b k (f i)) :
    LebesguePath p a b k fun t x => ∑ i ∈ s, f i t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using lebesguePath_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y]

theorem LebesguePath.linear {f : ℝ → X → V} (h : LebesguePath p a b k f) (T : V →L[ℝ] Y) :
    LebesguePath p a b k fun t x => T (f t x) := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨fun t => T.compLpL p volume (F t), path_linear hF _, fun t ht => ?_⟩
  filter_upwards [T.coeFn_compLp (F t), h t ht] with x h₁ h₂
  rw [← h₂]
  exact h₁

/-- Hölder products of two paths. -/
theorem LebesguePath.apply₂ {q s : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ s)] [ENNReal.HolderTriple p q s]
    (T : U →L[ℝ] V →L[ℝ] Y) {f : ℝ → X → U} {g : ℝ → X → V} (hf : LebesguePath p a b k f)
    (hg : LebesguePath q a b k g) : LebesguePath s a b k fun t x => T (f t x) (g t x) := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨fun t => T.holderL volume p q s (F t) (G t), path_bilinear _ hF hG, fun t ht => ?_⟩
  filter_upwards [T.coeFn_holder (r := s) (F t) (G t), hf t ht, hg t ht] with x h₁ h₂ h₃
  rw [← h₂, ← h₃]
  exact h₁

end Lebesgue

section Conversions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The bounded class itself. -/
theorem MultiplierPath.lebesgue {f : ℝ → X → V} (h : MultiplierPath a b k r f) :
    LebesguePath ⊤ a b k f := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨fun t => W.value r (F t), path_linear hF _, h⟩

variable [FiniteDimensional ℝ V]

/-- The square integrable class itself. -/
theorem SobolevPath.lebesgue {f : ℝ → X → V} (h : SobolevPath a b k r f) :
    LebesguePath 2 a b k f := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨fun t => H.value r (F t), path_linear hF _, h⟩

/-- Two derivatives control every higher Lebesgue norm. -/
theorem SobolevPath.power {f : ℝ → X → V} (h : SobolevPath a b k 2 f) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 2 ≤ p) : LebesguePath p a b k f := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨fun t => Inclusions.toPower V p hp (F t), path_linear hF _, fun t ht =>
    (Inclusions.toPower_ae p hp (F t)).trans (h t ht)⟩

/-- Multiplication of a path in `H^r` by a path in `W^{r,∞}`. -/
theorem SobolevPath.multiply {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (T : U →L[ℝ] V →L[ℝ] Y) {f : ℝ → X → U} {g : ℝ → X → V} (hf : MultiplierPath a b k r f)
    (hg : SobolevPath a b k r g) : SobolevPath a b k r fun t x => T (f t x) (g t x) := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨fun t => Sobolev.Multipliers.multiply r T (F t) (G t), path_bilinear _ hF hG,
    fun t ht => ?_⟩
  filter_upwards [Sobolev.Multipliers.multiply_ae T (F t) (G t), hf t ht, hg t ht] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

end Conversions
end Curvature.Coulomb.Window
