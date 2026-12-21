import Curvature.Einstein.Reduced.Jet
import Curvature.Einstein.Cauchy
import Curvature.Einstein.Inversion
import Curvature.Einstein.Coordinates

/-!
# The reduced source and its quadratic coefficients

For `st:einstein-a:reduced-def` and `st:einstein-a:ricci` (3),
bidegree certificates retain separate counts of the inverse-metric
and first-jet entries. In particular every coefficient is smooth on
the full invertible locus, with no restriction on the signature.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein

open RicciCoordinates (G Q L D Jet Bidegree)

def P : Source := fun z p => symmetric (Q z.val⁻¹ (jetArray p))
  (RicciCoordinates.Q_symm (jetArray_symm p) _)

def reducedSource : Source := fun z p =>
  symmetric (Matrix.of (sourcePolynomial z.val⁻¹ (jetArray p)))
    (sourcePolynomial_symm _ p)

theorem P_apply (z : Sym 4) (p : FirstJet) :
    (P z p).val = Q z.val⁻¹ (jetArray p) := rfl

theorem reducedSource_apply (z : Sym 4) (p : FirstJet) (i j : Fin 4) :
    (reducedSource z p).val i j = 2 * (P z p).val i j +
      2 * ∑ k, christoffel z p k i j * gauge z p k := rfl

theorem P_homogeneous (z : Sym 4) (p : FirstJet) (r : ℝ) :
    P z (r • p) = (r^2) • P z p := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have he := (RicciCoordinates.Q_degree i j).homogeneous 1 r z.val⁻¹ (jetArray p)
  simp only [one_smul,one_pow,one_mul] at he
  exact he

theorem reducedSource_homogeneous (z : Sym 4) (p : FirstJet) (r : ℝ) :
    reducedSource z (r • p) = (r^2) • reducedSource z p := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have he := (source_degree i j).homogeneous 1 r z.val⁻¹ (jetArray p)
  simp only [one_smul,one_pow,one_mul] at he
  exact he

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set F}
    {d m n : ℕ} {k : ℕ∞ω}

theorem symmetric_entry {g : F → Sym d} (hg : ContDiffOn ℝ k g U) (i j : Fin d) :
    ContDiffOn ℝ k (fun x => (g x).val i j) U :=
  (entry d i j).contDiff.comp_contDiffOn
    ((selfAdjoint.submodule ℝ (Mat d)).subtypeL.contDiff.comp_contDiffOn hg)

theorem symmetric_smooth {g : F → Sym d}
    (h : ∀ i j, ContDiffOn ℝ k (fun x => (g x).val i j) U) : ContDiffOn ℝ k g U := by
  have hc : ContDiffOn ℝ k (independentEntries d ∘ g) U :=
    contDiffOn_pi.mpr fun p => h p.val.1 p.val.2
  exact ((independentEntries d).symm.contDiff.comp_contDiffOn hc).congr
    fun x _ => ((independentEntries d).symm_apply_apply (g x)).symm

theorem inverse_entry {g : F → Sym 4} (hg : ContDiffOn ℝ ∞ g U)
    (hd : MapsTo g U regular) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (g x).val⁻¹ i j) U :=
  (inverse_entry_smooth i j).comp hg hd

theorem polynomial_smooth {f : Mat 4 → Jet 4 → ℝ} (hf : Bidegree m n f)
    {g : F → Sym 4} {p : F → FirstJet} (hg : ContDiffOn ℝ ∞ g U) (hd : MapsTo g U regular)
    (hp : ∀ i, ContDiffOn ℝ ∞ (fun x => p x i) U) :
    ContDiffOn ℝ ∞ (fun x => f (g x).val⁻¹ (jetArray (p x))) U := by
  induction hf with
  | matrix i j => exact inverse_entry hg hd i j
  | jet i j l => exact symmetric_entry (hp i) j l
  | scale c _ ih => exact contDiffOn_const.mul ih
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | sub _ _ h₁ h₂ => exact h₁.sub h₂
  | sum _ ih => exact ContDiffOn.sum fun i _ => ih i
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

theorem P_smooth {g : F → Sym 4} {p : F → FirstJet}
    (hg : ContDiffOn ℝ ∞ g U) (hd : MapsTo g U regular)
    (hp : ∀ i, ContDiffOn ℝ ∞ (fun x => p x i) U) :
    ContDiffOn ℝ ∞ (fun x => P (g x) (p x)) U :=
  symmetric_smooth fun i j => polynomial_smooth (RicciCoordinates.Q_degree i j) hg hd hp

theorem reducedSource_smooth {g : F → Sym 4} {p : F → FirstJet}
    (hg : ContDiffOn ℝ ∞ g U) (hd : MapsTo g U regular)
    (hp : ∀ i, ContDiffOn ℝ ∞ (fun x => p x i) U) :
    ContDiffOn ℝ ∞ (fun x => reducedSource (g x) (p x)) U :=
  symmetric_smooth fun i j => polynomial_smooth (source_degree i j) hg hd hp

theorem reducedSource_joint : ContDiffOn ℝ ∞ (Function.uncurry reducedSource)
    (regular ×ˢ (univ : Set FirstJet)) :=
  reducedSource_smooth (p := Prod.snd) contDiffOn_fst (fun _ h => h.1)
    (contDiffOn_pi.mp contDiffOn_snd)

end Smooth
end Curvature.Einstein
