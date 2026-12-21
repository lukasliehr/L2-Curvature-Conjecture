import Curvature.Cartan.CurvatureSign.Local
import Curvature.Bel.Conventions.Fibre

/-!
# Raising either of the last curvature slots

Definitions 38.1 and 122.1. The endomorphism raises the third slot.
Literal raising of the fourth one has the opposite sign. Every identity
uses an arbitrary basis of the full tangent fibre.
-/

open Module
open scoped Manifold ContDiff
noncomputable section

namespace Curvature.Cartan

open Tensor
open Bel (entries)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {g : BilinearField I M} (hg : SmoothMetric I g)
    {p : M} (e : Basis Slot ℝ (TangentSpace I p))

def gram (g : BilinearField I M) {p : M} (e : Basis Slot ℝ (TangentSpace I p)) :
    Matrix Slot Slot ℝ := Matrix.of fun i j => g p (e i) (e j)

theorem inverse_gram (i j : Slot) :
    e.dualBasis i ((hg.flat p).symm (e.dualBasis j)) = (gram g e)⁻¹ i j :=
  inverse_entry e (hg.flat p) (hg.symm p) i j

theorem curvature_entry (a b c d : Slot) :
    entries e (hg.jetTensor 0 p) a b c d = hg.four p (e a) (e b) (e c) (e d) := by
  letI := tangent_finite I p
  rw [Bel.entries_apply,Bel.value,SmoothMetric.jetTensor,LinearEquiv.apply_symm_apply]
  rfl

theorem cartan_entry (a b c d : Slot) :
    g p (e a) (hg.mixed p (e c) (e d) (e b)) = entries e (hg.jetTensor 0 p) a b c d := by
  rw [curvature_entry,hg.pair_symmetry,hg.lower_mixed,hg.symm]

def raised (j : Fin 4) (p : M) : Tensor (TangentSpace I p) 1 3 :=
  (lower (hg.flat p) (0 : Fin 1) j).symm (hg.jetTensor 0 p)

def omega (a b d c : Slot) : ℝ := components e 1 3 (raised hg 2 p) (![d],![a,b,c])

def literal (a b c d : Slot) : ℝ := components e 1 3 (raised hg 3 p) (![d],![a,b,c])

theorem lower_raised (j : Fin 4) (p : M) :
    lower (hg.flat p) (0 : Fin 1) j (raised hg j p) = hg.jetTensor 0 p :=
  LinearEquiv.apply_symm_apply _ _

private theorem up (d : Slot) :
    Fin.insertNth (α := fun _ => Slot) (0 : Fin 1) d Fin.elim0 = ![d] := by
  funext k; fin_cases k; rfl

private theorem third (a b c d : Slot) :
    Fin.insertNth (α := fun _ => Slot) (2 : Fin 4) d ![a,b,c] = ![a,b,d,c] := by
  funext k; fin_cases k <;> rfl

private theorem fourth (a b c d : Slot) :
    Fin.insertNth (α := fun _ => Slot) (3 : Fin 4) d ![a,b,c] = ![a,b,c,d] := by
  funext k; fin_cases k <;> rfl

theorem omega_entry (a b d c : Slot) :
    omega hg e a b d c = ∑ j, (gram g e)⁻¹ d j * hg.four p (e a) (e b) (e j) (e c) := by
  rw [omega,← up,raised,raise_components _ _ (hg.symm p)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [third,← curvature_entry hg e a b j c]
  rfl

theorem literal_entry (a b c d : Slot) :
    literal hg e a b c d = ∑ j, (gram g e)⁻¹ d j * hg.four p (e a) (e b) (e c) (e j) := by
  rw [literal,← up,raised,raise_components _ _ (hg.symm p)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fourth,← curvature_entry hg e a b c j]
  rfl

theorem omega_lower (a b c d : Slot) :
    (∑ j, gram g e d j * omega hg e a b j c) = hg.four p (e a) (e b) (e d) (e c) := by
  have h := lower_components e (hg.flat p) (hg.symm p) 0 2 (raised hg 2 p)
    Fin.elim0 ![a,b,c] d
  simp only [lower_raised,third,up] at h
  exact h.symm.trans (curvature_entry hg e a b d c)

theorem literal_lower (a b c d : Slot) :
    (∑ j, gram g e d j * literal hg e a b c j) = hg.four p (e a) (e b) (e c) (e d) := by
  have h := lower_components e (hg.flat p) (hg.symm p) 0 3 (raised hg 3 p)
    Fin.elim0 ![a,b,c] d
  simp only [lower_raised,fourth,up] at h
  exact h.symm.trans (curvature_entry hg e a b c d)

theorem omega_mixed (a b d c : Slot) :
    omega hg e a b d c = e.dualBasis d (hg.mixed p (e a) (e b) (e c)) := by
  rw [omega_entry]
  let X := hg.mixed p (e a) (e b) (e c)
  have he := (e.dualBasis.sum_repr (hg.flat p X))
  have h := congrArg (fun u => e.dualBasis d ((hg.flat p).symm u)) he
  simp only [map_sum,map_smul,smul_eq_mul,LinearEquiv.symm_apply_apply,
    Module.Basis.dualBasis_repr,inverse_gram] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,hg.lower_mixed]
  rfl

theorem omega_sign (a b d c : Slot) : omega hg e a b d c = -literal hg e a b c d := by
  rw [omega_entry,literal_entry,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hg.four_swap_last,mul_neg]

end Curvature.Cartan
