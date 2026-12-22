import Curvature.Initial.SelectedInverse.Complete

/-!
# The selected physical seed and its initial Cauchy map, `st:active-inverse:selected:main`
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedInverse
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Data Sign p)
open Optical.NormalData (plus minus)
open CauchyRows (Rows X X₂)
open FIO.Coercivity (Hypotheses AnnularBound velocity spatial)
open FIO.Spectral (Energy)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {τ : ℝ} {D : Data g h u (3/2)}
    {d : FIO.Branch.Data}

open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open StripSelection (Frame)
open SelectedGeometry (parameters input)
variable {c₀ : Choices} {A : Setup c₀} {p₀ : Parameters A}
    (P : SelectedParameters p₀) (W : SelectedSeed.Selection P)
    (L : SelectedGraphs.Constants W.strip P.spatial)

theorem signs (u : Seed) :
    p (p u minus) plus = (fun z => -u (z.1,-z.2)) ∧ p (p u minus) minus = u := by
  constructor
  · rw [p,Optical.NormalData.signed_plus,p,Optical.NormalData.signed_minus]
  funext z
  simp [p]

theorem prefactor (v : Seed) (b : Inversion.Amplitude) (f : Space → ℂ) (x : Space) :
    (∫ ξ, Differentiate.integrand v b f x ξ) =
      (2 * Real.pi)^((3:ℝ)/2) • Differentiate.T v b f x := by
  rw [Differentiate.T,smul_smul,Differentiate.normalization,← Real.rpow_add (by positivity),
    show (3:ℝ)/2 + -3/2 = 0 by ring,Real.rpow_zero,one_smul]

structure Result (g h : Field) (u : Seed) : Prop where
  bound : 2 ≤ EnergyMap.cost 4
  charts : ∀ σ, SelectedSeed.Charts g (p (p u minus) σ) (Optical.PreparedInitial.M₀ u)
  orientation : p (p u minus) plus = (fun z => -u (z.1,-z.2)) ∧ p (p u minus) minus = u
  inverse : Invertible g h u

theorem selected :
    ∃ (W : SelectedSeed.Selection P) (δ : ℝ), δ ∈ Ioc (0:ℝ) p₀.η₁ ∧
      ∃ ht : δ ≤ SelectedSeed.threshold P W,
        ∀ (T : CutoffInput p₀) (hs : T.d.η.toReal ≤ δ) (B : Frame),
          SelectedSeed.Result P W T (hs.trans ht) B ∧
          Result T.h T.g (SelectedSeed.phase P W T (hs.trans ht) B) := by
  obtain ⟨W⟩ := PhysicalSeed.exists_choice P.choices P.spatial
  obtain ⟨L⟩ := SelectedGraphs.constants W.strip P.spatial
  obtain ⟨δ,hδ,ht,H⟩ := uniform P W L
  refine ⟨W,δ,hδ,ht,fun T hs B => ?_⟩
  obtain ⟨ha,hb⟩ := H T hs B
  exact ⟨ha,⟨cost_ge,ha.orderings minus,signs _,hb⟩⟩

/-- The extension is taken from the given annular input as soon as
the original norm obeys the common threshold. All directions and
all choices of horizontal axes use that threshold. -/
theorem main :
    ∃ (W : SelectedSeed.Selection P) (δ : ℝ), δ ∈ Ioc (0:ℝ) p₀.η₁ ∧
      ∀ (d : Annulus.Input), d.η ≤ ENNReal.ofReal δ →
        ∃ (T : CutoffInput p₀) (ht : T.d.η.toReal ≤ SelectedSeed.threshold P W),
          T.d = d ∧ ∀ B : Frame, SelectedSeed.Result P W T ht B ∧
            Result T.h T.g (SelectedSeed.phase P W T ht B) := by
  obtain ⟨W,δ,hδ,ht,H⟩ := selected P
  refine ⟨W,δ,hδ,fun d hd => ?_⟩
  let T : CutoffInput p₀ := ⟨d,hd.trans (ENNReal.ofReal_le_ofReal hδ.2)⟩
  have he : T.d.η.toReal ≤ δ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq (ENNReal.toReal_ofReal hδ.1.le)
  exact ⟨T,he.trans ht,rfl,H T he⟩

end Curvature.Initial.SelectedInverse
