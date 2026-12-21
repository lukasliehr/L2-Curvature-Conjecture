import Curvature.Einstein.Ricci.Open

/-!
# Within-derivative curvature and gauge components

For `st:einstein-a:ricci` (5), take the curvature trace in its original
slot order. Only the values of the matrix field on the prescribed
domain enter the derivatives. On its interior this gives the actual
Ricci tensor in the coordinate basis.
-/

open Filter Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein
open Sobolev (axis)

def ΓWithin (D : Set X) (g : X → Sym 4) (k i j : Fin 4) (x : X) :=
  christoffel (g x) (jetWithin D g x) k i j

def CWithin (D : Set X) (g : X → Sym 4) (j : Fin 4) (x : X) :=
  gauge (g x) (jetWithin D g x) j

def nablaCWithin (D : Set X) (g : X → Sym 4) (x : X) (i j : Fin 4) :=
  fderivWithin ℝ (CWithin D g j) D x (axis i) -
    ∑ k, ΓWithin D g k i j x * CWithin D g k x

/-- The output is k and the vector acted on is j. -/
def curvatureWithin (D : Set X) (g : X → Sym 4) (x : X) (k j a b : Fin 4) :=
  fderivWithin ℝ (ΓWithin D g k b j) D x (axis a) -
    fderivWithin ℝ (ΓWithin D g k a j) D x (axis b) +
    (∑ l, ΓWithin D g k a l x * ΓWithin D g l b j x) -
    (∑ l, ΓWithin D g k b l x * ΓWithin D g l a j x)

def ricciWithin (D : Set X) (g : X → Sym 4) (x : X) (i j : Fin 4) :=
  ∑ k, curvatureWithin D g x k j k i

def reducedWithinAt (D : Set X) (g : X → Sym 4) (x : X) : Prop :=
  ∀ i j, ricciWithin D g x i j -
    (1/2:ℝ) * (nablaCWithin D g x i j + nablaCWithin D g x j i) = 0

variable {g : X → Sym 4} {D : Set X} {x : X}

theorem ΓWithin_germ (hx : x ∈ interior D) (k i j : Fin 4) :
    ΓWithin D g k i j =ᶠ[𝓝 x] Γ g k i j :=
  (isOpen_interior.eventually_mem hx).mono fun _ hy => by rw [ΓWithin,jetWithin_eq hy]; rfl

theorem CWithin_germ (hx : x ∈ interior D) (j : Fin 4) :
    CWithin D g j =ᶠ[𝓝 x] C g j :=
  (isOpen_interior.eventually_mem hx).mono fun _ hy => by rw [CWithin,jetWithin_eq hy]; rfl

theorem ΓWithin_deriv (hx : x ∈ interior D) (k i j : Fin 4) :
    fderivWithin ℝ (ΓWithin D g k i j) D x = fderiv ℝ (Γ g k i j) x := by
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  exact (ΓWithin_germ hx k i j).fderiv_eq

theorem CWithin_deriv (hx : x ∈ interior D) (j : Fin 4) :
    fderivWithin ℝ (CWithin D g j) D x = fderiv ℝ (C g j) x := by
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  exact (CWithin_germ hx j).fderiv_eq

theorem nablaCWithin_eq (hx : x ∈ interior D) (i j : Fin 4) :
    nablaCWithin D g x i j = nablaC g x i j := by
  simp only [nablaCWithin,CWithin_deriv hx,(ΓWithin_germ hx _ _ _).eq_of_nhds,
    (CWithin_germ hx _).eq_of_nhds]
  rfl

theorem ricciWithin_eq (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular)
    (hx : x ∈ interior D) (i j : Fin 4) :
    ricciWithin D g x i j = Chart.ricci (metric g) x (axis i) (axis j) := by
  have hc := hg.mono (interior_subset (s := D))
  have hm := metric₂ isOpen_interior hc (hd.mono_left interior_subset)
  refine Eq.trans ?_ (RicciCoordinates.ricci_chart hm (raw_smooth hc) hx i j)
  simp only [ricciWithin,curvatureWithin,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ΓWithin_deriv hx,(ΓWithin_germ hx _ _ _).eq_of_nhds,
    RicciCoordinates.ricci,Matrix.of_apply,RicciCoordinates.part,
    (christoffel_germ isOpen_interior hc hx _ _ _).fderiv_eq,
    (christoffel_germ isOpen_interior hc hx _ _ _).eq_of_nhds]
  rfl

theorem reducedWithinAt_iff (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular)
    (hx : x ∈ interior D) : reducedWithinAt D g x ↔ reducedAt g x := by
  simp only [reducedWithinAt,reducedAt,ricciWithin_eq hg hd hx,nablaCWithin_eq hx]

variable (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular)

include hu hg

theorem jetWithin_smooth (i : Fin 4) : ContDiffOn ℝ ∞ (fun x => jetWithin D g x i) D :=
  (hg.fderivWithin hu (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

include hd

theorem ΓWithin_smooth (k i j : Fin 4) : ContDiffOn ℝ ∞ (ΓWithin D g k i j) D :=
  polynomial_smooth (p := jetWithin D g) (RicciCoordinates.G_degree k i j) hg hd
    (jetWithin_smooth hu hg)

theorem CWithin_smooth (j : Fin 4) : ContDiffOn ℝ ∞ (CWithin D g j) D :=
  polynomial_smooth (p := jetWithin D g) (gauge_degree j) hg hd (jetWithin_smooth hu hg)

theorem ΓWithin_partial_smooth (k i j a : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => fderivWithin ℝ (ΓWithin D g k i j) D x (axis a)) D :=
  ((ΓWithin_smooth hu hg hd k i j).fderivWithin hu
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem CWithin_partial_smooth (j a : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => fderivWithin ℝ (CWithin D g j) D x (axis a)) D :=
  ((CWithin_smooth hu hg hd j).fderivWithin hu
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem ricciWithin_smooth (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => ricciWithin D g x i j) D := by
  let c := ΓWithin_smooth hu hg hd
  let p := ΓWithin_partial_smooth hu hg hd
  exact ContDiffOn.sum fun k _ => ((((p k i j k).sub (p k k j i)).add
    (ContDiffOn.sum fun l _ => (c k k l).mul (c l i j))).sub
      (ContDiffOn.sum fun l _ => (c k i l).mul (c l k j)))

theorem waveWithin_smooth (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => waveWithin D g x i j) D := by
  refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    (inverse_entry hg hd a b).mul ?_
  exact symmetric_entry (((jetWithin_smooth hu hg b).fderivWithin hu
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply (contDiffOn_const (c := axis a))) i j

end Curvature.Einstein
