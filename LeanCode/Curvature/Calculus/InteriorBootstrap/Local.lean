import Curvature.Weighted.Anchored.Regularity.Local

/-!
# Local integer orders of a scalar divergence equation

For `st:fd006-1:interior-bootstrap`, differentiate one coordinate
at a time. At each step the correction is a smooth coefficient
times the current weak gradient, with its own weak divergence.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Calculus.InteriorBootstrap
open Sobolev Mixed Weighted
open Elliptic.DifferenceQuotient (Coefficient coord coord_smoothOn applyField WeakDivergence local_hessian)


abbrev part (Ω : Region) (i : Fin 3) (f : X → ℝ) :=
  derivative Ω (unitIndex i) f

def flux (Ω : Region) (q : X → Coefficient 3) (u : X → ℝ) :=
  applyField q (Weighted.gradient Ω u)

def div (Ω : Region) (F : X → X) (x : X) :=
  ∑ i : Fin 3, part Ω i (fun y => F y i) x

variable {Ω : Region} {m : ℕ} {u v f A b : X → ℝ} {F G : X → X}
    {q : X → Coefficient 3}

theorem promote (h : LocalSobolev Ω 1 u)
    (hd : ∀ i, LocalSobolev Ω m (part Ω i u)) : LocalSobolev Ω (m+1) u := by
  refine ⟨h.localL2,?_⟩
  rintro ⟨α,hα⟩
  change ∃ v, LocalL2 Ω v ∧ HasWeakPartial Ω α u v
  have ha := Weighted.mem_indices.mp hα
  induction α using Mixed.index_induction with
  | base =>
    refine ⟨_,h.localL2,?_⟩
    rw [HasWeakPartial,coordinateDirections_zero]
    exact HasWeakDeriv.refl h.localL2.locallyIntegrable
  | step α i _ =>
    rw [degree_step] at ha
    obtain ⟨v,hv,he⟩ := (hd i).exists_deriv ⟨α,Weighted.mem_indices.mpr (by omega)⟩
    exact ⟨v,hv,((h.first_weak i).append he).perm
      (List.perm_append_comm.trans (coordinateDirections_step α i).symm)⟩

theorem local_add (hu : LocalSobolev Ω m u) (hv : LocalSobolev Ω m v) :
    LocalSobolev Ω m (fun x => u x + v x) := by
  refine ⟨fun K hk hc => (hu.localL2 K hk hc).add (hv.localL2 K hk hc),fun a => ?_⟩
  obtain ⟨w,hw,hd⟩ := hu.exists_deriv a
  obtain ⟨z,hz,he⟩ := hv.exists_deriv a
  exact ⟨_,fun K hk hc => (hw K hk hc).add (hz K hk hc),hd.add he⟩

theorem local_sub (hu : LocalSobolev Ω m u) (hv : LocalSobolev Ω m v) :
    LocalSobolev Ω m (fun x => u x - v x) := by
  simpa only [smul_eq_mul,neg_one_mul,sub_eq_add_neg] using
    local_add hu (hv.mul_smooth (contDiffOn_const (c := (-1:ℝ))))

theorem local_sum {w : Fin 3 → X → ℝ} (h : ∀ i, LocalSobolev Ω m (w i)) :
    LocalSobolev Ω m (fun x => ∑ i, w i x) := by
  simp only [Fin.sum_univ_three]
  exact local_add (local_add (h 0) (h 1)) (h 2)

theorem flux_entry (Ω : Region) (q : X → Coefficient 3) (u : X → ℝ) (i : Fin 3) (x : X) :
    flux Ω q u x i = ∑ j : Fin 3, q x i j * part Ω j u x := rfl

theorem entry_smooth (hq : ContDiffOn ℝ ∞ q Ω) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => q x i j) Ω :=
  (Anchored.Regularity.entry i j).contDiff.comp_contDiffOn hq

theorem entry_deriv (hq : ContDiffOn ℝ ∞ q Ω) (i j k : Fin 3) {x : X} (hx : x ∈ Ω) :
    fderiv ℝ (fun y => q y i j) x (axis k) = coord k q x i j :=
  DFunLike.congr_fun ((Anchored.Regularity.entry i j).hasFDerivAt.comp x
    ((hq.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).fderiv (axis k)

theorem local_flux (hq : ContDiffOn ℝ ∞ q Ω) (hu : LocalSobolev Ω (m+1) u) (i : Fin 3) :
    LocalSobolev Ω m (fun x => flux Ω q u x i) := by
  simp only [flux_entry]
  exact local_sum (w := fun j x => q x i j * part Ω j u x)
    (fun j => (hu.first_derivative j).mul_smooth (entry_smooth hq i j))

theorem local_div (hF : ∀ i, LocalSobolev Ω (m+1) (fun x => F x i)) :
    LocalSobolev Ω m (div Ω F) :=
  local_sum (w := fun i => part Ω i (fun x => F x i)) fun i => (hF i).first_derivative i

theorem derivative_flux (hq : ContDiffOn ℝ ∞ q Ω) (hu : LocalSobolev Ω 2 u)
    (i k : Fin 3) :
    HasWeakDeriv volume Ω [axis k] (fun x => flux Ω q u x i)
      (fun x => flux Ω q (part Ω k u) x i + flux Ω (coord k q) u x i) := by
  have hh (j : Fin 3) : HasWeakDeriv volume Ω [axis k] (part Ω j u)
      (part Ω j (part Ω k u)) :=
    (hu.first_weak j).of_append (((hu.first_weak k).append
      ((hu.first_derivative k).first_weak j)).perm (List.Perm.swap _ _ []))
  simp only [flux_entry,← Finset.sum_add_distrib]
  apply HasWeakDeriv.finset_sum (u := fun j x => q x i j * part Ω j u x)
    (w := fun j x => q x i j * part Ω j (part Ω k u) x + coord k q x i j * part Ω j u x)
  intro j _
  refine ((hh j).mul_cutoff (entry_smooth hq i j)).congr EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simp only [smul_eq_mul,entry_deriv hq _ _ _ hx]

end Curvature.Calculus.InteriorBootstrap
