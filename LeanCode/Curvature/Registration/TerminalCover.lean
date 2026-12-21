import Curvature.Registration.TerminalCover.Chart
import Curvature.Calculus.SeparatedCenters

/-!
# Countable terminal cover with bounded overlap

Lemma 125.12 (`st:fd188-1:cover`). A single set of centres selected in
the original metric controls the small terminal patches, the larger
harmonic patches and all transported subsets. The integer bound is
chosen before the metric, scale and charts.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.TerminalCover

open Harmonic (X volumeMeasure)
open Atlas (coefficients)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {r : ℝ}

variable (p : FamilyParameters)

def N : ℕ := ⌈8 * (240/p.ρ₁)^3⌉₊

theorem radii : p.ρ₁ ≤ 1 ∧ p.ρ₁ ≤ 2*p.Rin ∧ 0 < 4*p.Rin ∧
    4*p.Rin < 4*p.R₂ ∧ 4*p.R₂ < 1 := by
  have ha := p.α_pos
  have hs : 1 ≤ √p.A := by simpa using Real.sqrt_le_sqrt p.A_ge
  have h₁ : p.ρ₁ ≤ 2*p.Rin := by
    rw [FamilyParameters.ρ₁,FamilyParameters.Rin,div_le_iff₀ (by positivity)]
    nlinarith
  have h₂ := p.chart_margin
  unfold FamilyParameters.R₀ FamilyParameters.θ at h₂
  unfold FamilyParameters.Rin FamilyParameters.R₂ at *
  exact ⟨by linarith,h₁,by linarith,by linarith,by linarith⟩

private theorem ratio (hr : 0 < r) :
    (8*(4*π/3)*(9*r)^3) / ((1/8)*(4*π/3)*(p.ρ₁*r/2)^3) ≤ (N p : ℝ) := by
  have hρ := p.scales_pos.1
  refine le_trans ?_ (Nat.le_ceil (8*(240/p.ρ₁)^3))
  field_simp
  norm_num

def Multiplicity {Y ι : Type*} (n : ℕ) (B : ι → Set Y) : Prop :=
  ∀ y, {i | y ∈ B i}.Finite ∧ {i | y ∈ B i}.ncard ≤ n

namespace Multiplicity

variable {Y Z ι : Type*} {n : ℕ} {B : ι → Set Y}

theorem mono (h : Multiplicity n B) {U : ι → Set Y} (hu : ∀ i, U i ⊆ B i) :
    Multiplicity n U := by
  intro y
  have hh : {i | y ∈ U i} ⊆ {i | y ∈ B i} := fun i hi => hu i hi
  exact ⟨(h y).1.subset hh,(ncard_le_ncard hh (h y).1).trans (h y).2⟩

theorem preimage (h : Multiplicity n B) (F : Z → Y) :
    Multiplicity n (fun i => F ⁻¹' B i) := fun z => h (F z)

theorem pullback (h : Multiplicity n B) (F : Z → Y) {U : ι → Set Z}
    (hu : ∀ i, U i ⊆ F ⁻¹' B i) : Multiplicity n U :=
  (h.preimage F).mono hu

end Multiplicity

variable (χ : M → OpenPartialHomeomorph M X)

/-- The same centres and charts are used throughout. -/
structure Cover (Z : Set M) : Prop where
  countable : Countable Z
  inner : ∀ x : M, ∃ q : Z, x ∈ patch (χ q.val) (4*p.Rin)
  outer : Multiplicity (N p) (fun q : Z => patch (χ q.val) (4*p.R₂))
  large : Multiplicity (N p) (fun q : Z => patch (χ q.val) 4)

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem exists_cover (hr : 0 < r) (hc : ∀ q, Chart hg q r (χ q)) :
    ∃ Z : Set M, Cover p χ Z := by
  obtain ⟨hρ,hsmall,hpos,hlt,hlarge⟩ := radii p
  have hρ' := p.scales_pos.1
  have hs := mul_pos hρ' hr
  have hsr : p.ρ₁*r ≤ r := mul_le_of_le_one_left hr.le hρ
  have hlow (q : M) := ((hc q).volumes hr (half_pos hs) (by linarith)).1
  have hupp (q : M) := ((hc q).volumes hr (show 0 < 9*r by positivity) le_rfl).2
  obtain ⟨Z,hZ,_,hcover,hcount⟩ := hg.separated_centers hs (by linarith : p.ρ₁*r ≤ 8*r)
    (by positivity : 0 < 1/8*(4*π/3)*(p.ρ₁*r/2)^3)
    (by positivity : 0 < 8*(4*π/3)*(9*r)^3) hlow
    (fun q => (measure_mono (show hg.spatialBall q (8*r+p.ρ₁*r/2) ⊆ hg.spatialBall q (9*r)
      from fun _ hx => lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal (by linarith)))).trans (hupp q))
  have hball : Multiplicity (N p) (fun q : Z => hg.spatialBall q.val (8*r)) := by
    intro x
    obtain ⟨hf,hn⟩ := hcount x
    refine ⟨hf,?_⟩
    exact_mod_cast hn.trans (ratio p hr)
  have h₄ : Multiplicity (N p) (fun q : Z => patch (χ q.val) 4) := by
    apply hball.mono
    intro q
    simpa only [show (2:ℝ)*4 = 8 by norm_num] using
      ((hc q.val).balls 4 ⟨by norm_num,by norm_num⟩).2
  refine ⟨Z,hZ,?_,h₄.mono (fun _ => patch_mono (by linarith)),h₄⟩
  intro x
  obtain ⟨q,hq⟩ := hcover x
  refine ⟨q,((hc q.val).balls _ ⟨hpos,by linarith⟩).1 ?_⟩
  exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal
    (by linarith [mul_le_mul_of_nonneg_right hsmall hr.le]))

theorem of_small {k : BilinearField I M} {δ : ℝ} (hr : 0 < r) (hδ : δ ≤ 1/2)
    (hc : ∀ q, Harmonic.SmallBalls.SmallChart hg k q hr δ 40 (χ q)) :
    ∃ Z : Set M, Cover p χ Z :=
  exists_cover p χ hr fun q => Chart.of_small (hc q) hδ

end Curvature.Registration.TerminalCover
