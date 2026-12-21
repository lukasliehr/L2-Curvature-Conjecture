import Curvature.Einstein.EndWaves.Strip
import Curvature.Einstein.EndWaves.Curvature

/-!
# A single wave on the expanding end annulus

For `st:fe001-1:waves`, the interval, slope and integral bound are
chosen from the uniform data before a particular wave is supplied.
The metric is represented in the fixed Euclidean spacetime coordinates.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.EndWaves

open Iteration (Uniform openSlab isOpen_openSlab metricField size Domain)
open Reduction (State E)
open CanonicalSlab (strictRegion)
open CanonicalData (g₀ g₁)

/-- The time direction fixes the future cone. All ambient curvature
slots use Cartesian coordinates and the graph measure is base volume. -/
structure Wave (m : ℕ) (r R a d B : ℝ) (h l : CanonicalData.Field) (g : X → Sym 4) : Prop where
  smooth : ContDiffOn ℝ ∞ g (openSlab (2*a))
  regular : MapsTo g (openSlab (2*a)) Einstein.regular
  lorentz : ∀ z ∈ openSlab (2*a), Symmetric.negativeIndex (g z).val = 1 ∧
    Symmetric.positiveIndex (g z).val = 3 ∧ futureTimelike (g z) (Pi.single 0 1) ∧
    (spatial (g z).val).PosDef
  initial : ∀ y ∈ annulus r R,
    g (point 0 y) = g₀ h y ∧ jet g (point 0 y) 0 = g₁ h (-l) y
  vacuum : ∀ t : ℝ, |t| < a → ∀ y ∈ annulus (r+1) (R-1),
    Chart.ricci (metric g) (point t y) = 0
  bounds : ∀ t : ℝ, |t| ≤ a → ∀ y : Domain,
    let z := point t y
    ‖(g z).val‖ ≤ 8 ∧ ‖(g z).val⁻¹‖ ≤ 8 ∧ jetNorm (jet g z) ≤ B ∧
      ‖(g z).val - (g (point 0 y)).val‖ ≤ 1/100
  graph : ∀ f : Domain → ℝ, ContDiff ℝ 1 f → (∀ x, f x ∈ Icc (-a/2) (a/2)) →
    (∀ x, ‖fderiv ℝ f x‖ ≤ d) →
    (∑ j ∈ Finset.range (m+1), ∫⁻ x, ENNReal.ofReal
      (∑ I : Fin (4+j) → Fin 4,
        (Chart.curvatureJet (metric g) j (point (f x) x) (Sobolev.axis ∘ I))^2)) ≤
      ENNReal.ofReal B

/-- All quantitative choices precede the radius R, the truncated
data, the reduced solution and the height function. -/
theorem wave_constants {m : ℕ} (hm : 1 ≤ m) {T M : ℝ} (hT : 0 < T) (hM : 1 ≤ M) :
    ∃ a d B : ℝ, 0 < a ∧ 0 < d ∧ 1 ≤ B ∧
    ∀ {r R H : ℝ} {C : ℕ → ℕ → ℝ} {G₀ v₀ : Domain → E}
      {G : Iteration.Field E} {U : Iteration.Field State} {h l A D : CanonicalData.Field},
      Uniform 4 T H C G₀ v₀ G U →
      HasData (openSlab T) (metricField G) (g₀ A) (g₁ A D) →
      EqOn A h (annulus r R) → EqOn D (-l) (annulus r R) →
      (∀ t ∈ Icc (-(T/2)) (T/2), size (m+1) (U t) ≤ M) →
      (∀ z ∈ strictRegion T speed (annulus r R), Chart.ricci (metric (metricField G)) z = 0) →
      Wave m r R a d B h l (metricField G) := by
  obtain ⟨a,ha,hat,hs,hc⟩ := choose_time hT M
  obtain ⟨d,B,hd,hB,hg⟩ := curvature_graph_bound hm ha hM
  refine ⟨a,d,max (jetBound M) B,ha,hd,hB.trans (le_max_right _ _),?_⟩
  intro r R H C G₀ v₀ G U h l A D hw hdata he hf hu hv
  have hi : openSlab (2*a) ⊆ openSlab T :=
    fun z hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
  refine ⟨hw.solves.smooth.mono hi,hw.solves.values.mono_left hi,?_,
    fun _ hy => canonical_agreement hT hdata he hf hy,
    fun _ ht _ hy => vacuum ha hat hc hv ht hy,?_,?_⟩
  · intro z hz
    obtain ⟨hn,hp,hfut,hsp,_⟩ := signature hw (hi hz)
    exact ⟨hn,hp,hfut,hsp⟩
  · intro t ht y
    have ht' := abs_le.mp ht
    have hz : point t y ∈ openSlab (2*a) :=
      Iteration.point_mem_openSlab (by constructor <;> linarith [ht'.1,ht'.2]) _
    have ht'' : t ∈ Icc (-(T/2)) (T/2) := by constructor <;> linarith [ht'.1,ht'.2]
    obtain ⟨_,_,_,_,h₁,h₂⟩ := signature hw (hi hz)
    have hp : 2 ≤ m+1 := by omega
    exact ⟨h₁,h₂,(jet_bound hw hp hT hu ht'' y).trans (le_max_left _ _),
      increment hw hp ha hat hu hs ht y⟩
  · intro f hreg hb hdf
    have hsub := Icc_subset_Icc (neg_le_neg hat.le) hat.le
    exact (hg hw hat (fun t ht => hu t (hsub ht)) f hreg hb hdf).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end Curvature.Einstein.EndWaves
