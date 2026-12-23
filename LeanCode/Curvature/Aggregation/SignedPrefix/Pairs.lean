import Curvature.Aggregation.Caps
import Mathlib.Data.Sym.Sym2

/-!
# Separated pairs of centres in a macrocap

Definition `st:zp-s136:signed-prefix`, the two sets of separated pairs. The unordered set consists
of the two-element subsets `{ν,ν'}` of `Γ(Ω)` with `r = √Λ|ν - ν'| ≥ r_*`, as elements of `Sym2` off
the diagonal. The ordered set contains both orderings of every such subset, so a sum of a symmetric
function over the ordered set is twice the sum over the unordered one. Both sets may be empty.
-/

open Finset
noncomputable section

namespace Curvature.Aggregation

open Angular (Sphere)

namespace CapSystem

variable {κ : CapConstants} {j : ℕ} (K : CapSystem κ j) (Ω : Set Sphere)

open Classical in
/-- The ordered separated pairs of centres in `Γ(Ω)`. -/
def orderedPairs : Finset (Sphere × Sphere) :=
  (K.centres Ω ×ˢ K.centres Ω).filter fun o => K.Separated o.1 o.2

open Classical in
/-- The two-element subsets `{ν,ν'}` of `Γ(Ω)` with `√Λ|ν - ν'| ≥ r_*`. -/
def separatedPairs : Finset (Sym2 Sphere) := (K.orderedPairs Ω).image fun o => s(o.1,o.2)

variable {K Ω} {ν ν' : Sphere}

theorem Separated.symm (h : K.Separated ν ν') : K.Separated ν' ν :=
  ⟨h.1.symm,by rw [K.r_symm]; exact h.2⟩

theorem mem_orderedPairs : (ν,ν') ∈ K.orderedPairs Ω ↔
    ν ∈ K.centres Ω ∧ ν' ∈ K.centres Ω ∧ K.Separated ν ν' := by
  classical
  rw [orderedPairs,mem_filter,mem_product,and_assoc]

theorem orderedPairs_swap (h : (ν,ν') ∈ K.orderedPairs Ω) : (ν',ν) ∈ K.orderedPairs Ω := by
  obtain ⟨h1,h2,h3⟩ := mem_orderedPairs.mp h
  exact mem_orderedPairs.mpr ⟨h2,h1,h3.symm⟩

/-- A two-element set belongs to the unordered set exactly if its points are separated centres of
`Γ(Ω)`. Both orderings then belong to the ordered set. -/
theorem mem_separatedPairs : s(ν,ν') ∈ K.separatedPairs Ω ↔
    ν ∈ K.centres Ω ∧ ν' ∈ K.centres Ω ∧ ν ≠ ν' ∧ κ.r ≤ (2^j : ℝ) ^ ((1:ℝ)/2) *
      ‖(ν : Angular.Space) - ν'‖ := by
  classical
  refine Iff.trans ?_ (mem_orderedPairs (K := K) (Ω := Ω) (ν := ν) (ν' := ν'))
  rw [separatedPairs,mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,h1,h2⟩
    rcases Sym2.eq_iff.mp h2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h1
    · exact orderedPairs_swap h1
  · exact fun h => ⟨(ν,ν'),h,rfl⟩

theorem not_isDiag {z : Sym2 Sphere} (hz : z ∈ K.separatedPairs Ω) : ¬z.IsDiag := by
  induction z with
  | h a b => exact fun h => (mem_separatedPairs.mp hz).2.2.1 (Sym2.mk_isDiag_iff.mp h)

/-- The sum over both orderings is twice the sum over the unordered pairs. -/
theorem sum_orderedPairs {M : Type*} [AddCommMonoid M] (F : Sphere → Sphere → M)
    (hF : ∀ a b, F a b = F b a) :
    ∑ o ∈ K.orderedPairs Ω, F o.1 o.2 =
      2 • ∑ z ∈ K.separatedPairs Ω, Sym2.lift ⟨F,hF⟩ z := by
  classical
  have h1 : ∑ o ∈ K.orderedPairs Ω, F o.1 o.2 =
      ∑ o ∈ K.orderedPairs Ω, Sym2.lift ⟨F,hF⟩ s(o.1,o.2) := rfl
  rw [h1,sum_comp (Sym2.lift ⟨F,hF⟩) fun o : Sphere × Sphere => s(o.1,o.2),smul_sum]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨⟨a,b⟩,h2,rfl⟩ := mem_image.mp hz
  have hab : a ≠ b := (mem_orderedPairs.mp h2).2.2.1
  have h3 : (K.orderedPairs Ω).filter (fun o => s(o.1,o.2) = s(a,b)) = {(a,b),(b,a)} := by
    ext ⟨x,y⟩
    rw [mem_filter,mem_insert,mem_singleton,Sym2.eq_iff,Prod.mk.injEq,Prod.mk.injEq]
    constructor
    · exact fun h => h.2
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨h2,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨orderedPairs_swap h2,Or.inr ⟨rfl,rfl⟩⟩
  rw [h3,card_pair fun h => hab (Prod.mk.inj h).1]

end CapSystem

end Curvature.Aggregation
