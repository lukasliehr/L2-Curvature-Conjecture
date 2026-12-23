import Curvature.Optical.Buffer.Angular.OrdinaryNorms
import Curvature.Optical.FixedFace.Broad.Ordinary
import Curvature.Optical.FixedFace.Ordinary.Families

/-!
# The ordinary norms over the family of prepared faces

For `st:fd115-1:ordinary`. The broad ordinary lemma on the level `-v` of `U₋` bounds the norms in
`L^q_yL^∞_t`, `q = 2,4`, of `χ,ζ,κ,κ̄,d,ν,k_P`, the traces of `Bb,Bτ,d_Pτ` and the bulk norms of
the energies and of `D_B^Pχ̂,d_Pc,Lc,Bc` by `Cη`, where C depends on `K_b` and Λ alone. The
relation `≲ η` records this uniformity over all faces with these constants.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Cylinder (Base domain)
open FixedFace (Dominated broad_ordinary full)
open NormalData (minus)
open PhaseSlab (amplitude)
open Sharp (X)
open Sharp.Frame (SlabField Smooth)
open scoped Curvature.Optical.FixedFace

theorem parts_le {a b c : ℝ≥0∞} (h : a + b ≤ c) : a ≤ c ∧ b ≤ c :=
  ⟨le_self_add.trans h,le_add_self.trans h⟩

theorem dominated_sum {ι κ : Type*} (s : Finset κ) {f : κ → ι → ℝ≥0∞} {w : ι → ℝ≥0∞}
    (h : ∀ j ∈ s, f j ≲ w) : (fun i => ∑ j ∈ s, f j i) ≲ w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_le fun i => by simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {K Λ : ℝ}

/-- The size η of the data of a face. -/
def etaSize (F : SignedFace K Λ) : ℝ≥0∞ := ENNReal.ofReal F.η

theorem dominated_eta {f : SignedFace K Λ → ℝ≥0∞} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ F, f F ≤ ENNReal.ofReal (A*F.η)) : f ≲ etaSize :=
  .of_real A fun F => (h F).trans_eq (ENNReal.ofReal_mul hA)

theorem etaSize_le (F : SignedFace K Λ) : etaSize F ≤ 1 := ENNReal.ofReal_le_one.mpr F.size.2

namespace SignedFace

/-- The supremum over all sections of the norm in `L^q(P_t)` of an ordinary length. -/
def sect (q : ℝ≥0∞) (m : OrdinaryLength) (F : SignedFace K Λ) : ℝ≥0∞ :=
  ⨆ t ∈ Icc 0 F.S, F.face.sectionPower F.B q (F.face.ordinary F.B m) t

/-- The bulk norm for `dt dA_t` of an ordinary length. -/
def bulk (m : OrdinaryLength) (F : SignedFace K Λ) : ℝ≥0∞ :=
  F.face.norm₂ F.B (F.face.ordinary F.B m)

theorem le_sect (q : ℝ≥0∞) (m : OrdinaryLength) (F : SignedFace K Λ) {t : ℝ}
    (ht : t ∈ Icc 0 F.S) :
    F.face.sectionPower F.B q (F.face.ordinary F.B m) t ≤ sect q m F :=
  le_iSup₂ (f := fun t (_ : t ∈ Icc 0 F.S) =>
    F.face.sectionPower F.B q (F.face.ordinary F.B m) t) t ht

/-- A length is a Borel function on every face. -/
def Tame (K Λ : ℝ) (m : OrdinaryLength) : Prop :=
  ∀ F : SignedFace K Λ, Measurable ((F.face.sheet F.B).restrict (F.face.ordinary F.B m))

theorem sect_list {n : ℕ} {c : ℝ≥0} {m : OrdinaryLength} (i : Fin n → OrdinaryLength) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hm : ∀ j, Tame K Λ (i j)) (hs : ∀ j, sect (K := K) (Λ := Λ) q (i j) ≲ etaSize)
    (h : ∀ F : SignedFace K Λ, ∀ p : ℝ × Space, p.1 ∈ Icc 0 F.S →
      F.face.ordinary F.B m p ≤ c * ∑ j, F.face.ordinary F.B (i j) p) :
    sect (K := K) (Λ := Λ) q m ≲ etaSize := by
  refine .trans (g := fun F => ∑ j, sect q (i j) F) ⟨c,fun F => iSup₂_le fun t ht => ?_⟩
    (dominated_sum _ fun j _ => hs j)
  exact (F.face.sectionPower_sum Finset.univ c (fun j _ => hm j F)
    (fun p hp => h F p hp.1) hq ht).trans (mul_le_mul_right
      (Finset.sum_le_sum fun j _ => le_sect q (i j) F ht) _)

theorem bulk_list {n : ℕ} {c : ℝ≥0} {m : OrdinaryLength} (i : Fin n → OrdinaryLength)
    (hm : ∀ j, Tame K Λ (i j)) (hs : ∀ j, bulk (K := K) (Λ := Λ) (i j) ≲ etaSize)
    (h : ∀ F : SignedFace K Λ, ∀ p : ℝ × Space, p.1 ∈ Icc 0 F.S →
      F.face.ordinary F.B m p ≤ c * ∑ j, F.face.ordinary F.B (i j) p) :
    bulk (K := K) (Λ := Λ) m ≲ etaSize := by
  refine .trans (g := fun F => ∑ j, bulk (i j) F) ⟨c,fun F => ?_⟩
    (dominated_sum _ fun j _ => hs j)
  exact F.face.norm₂_sum Finset.univ c (fun j _ => hm j F) fun p hp => h F p hp.1

/-! ### The fields of the broad ordinary lemma -/

section Primary

theorem tame_of {m : OrdinaryLength} {r : SignedFace K Λ → ℕ}
    {H : ∀ F : SignedFace K Λ, SlabField 0 (r F)}
    (h : ∀ F : SignedFace K Λ, F.Represents (F.face.ordinary F.B m) (H F)) : Tame K Λ m :=
  fun F => (h F).measurable

theorem sect_of {m : OrdinaryLength} {r : SignedFace K Λ → ℕ}
    {H : ∀ F : SignedFace K Λ, SlabField 0 (r F)}
    (h : ∀ F : SignedFace K Λ, F.Represents (F.face.ordinary F.B m) (H F)) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    (hb : (fun F => F.I.leaf.mixed (H F) q) ≲ etaSize) : sect (K := K) (Λ := Λ) q m ≲ etaSize :=
  .trans ⟨4,fun F => iSup₂_le fun _ ht => (h F).section_le hq hq' ht⟩ hb

theorem bulk_of {m : OrdinaryLength} {r : SignedFace K Λ → ℕ}
    {H : ∀ F : SignedFace K Λ, SlabField 0 (r F)}
    (h : ∀ F : SignedFace K Λ, F.Represents (F.face.ordinary F.B m) (H F))
    (hb : (fun F => eLpNorm (F.I.leaf.length (H F)) 2 F.I.leaf.μ) ≲ etaSize) :
    bulk (K := K) (Λ := Λ) m ≲ etaSize :=
  .trans (.of_real (2*√K) fun F => (h F).bulk_le) hb

end Primary

/-- The bounds of the broad ordinary lemma on the level `-v` of `U₋`. -/
theorem broad_bounds (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) :
    (∀ i : Fin 7, ((fun F : SignedFace K Λ => F.I.leaf.mixed (F.I.first i) 2) ≲ etaSize) ∧
      ((fun F : SignedFace K Λ => F.I.leaf.mixed (F.I.first i) 4) ≲ etaSize)) ∧
    ((fun F : SignedFace K Λ => F.I.leaf.E₀ (F.I.coords.shear F.I.level)) ≲ etaSize) ∧
    ((fun F : SignedFace K Λ => F.I.leaf.E₀ (F.I.coords.torsion F.I.level)) ≲ etaSize) ∧
    ((fun F : SignedFace K Λ => eLpNorm (F.I.leaf.length (F.I.coords.incomingField F.I.level)) 2
      F.I.leaf.μ) ≲ etaSize) ∧
    ((fun F : SignedFace K Λ => F.I.leaf.S (F.I.coords.sectionGradient F.I.level F.I.coords.tau)) ≲
      etaSize) ∧
    ((fun F : SignedFace K Λ => F.I.leaf.S (F.I.coords.onFace F.I.level
      F.I.coords.incomingTrace)) ≲ etaSize) ∧
    ((fun F : SignedFace K Λ => F.I.leaf.S (F.I.coords.onFace F.I.level
      F.I.coords.incomingLapse)) ≲ etaSize) ∧
    ((fun F : SignedFace K Λ => eLpNorm (F.I.leaf.length (F.I.coords.sectionGradient F.I.level
      F.I.coords.quotient)) 2 F.I.leaf.μ) ≲ etaSize) ∧
    ((fun F : SignedFace K Λ => eLpNorm (F.I.leaf.length (F.I.leaf.DL (F.I.coords.onFace F.I.level
      F.I.coords.quotient))) 2 F.I.leaf.μ) ≲ etaSize) ∧
    ((fun F : SignedFace K Λ => eLpNorm (F.I.leaf.length (F.I.coords.onFace F.I.level fun p =>
      fderivWithin ℝ F.I.coords.quotient (Lapse.slab F.S) p
        (FixedFace.Lbar F.I.slab F.I.coords.U p))) 2 F.I.leaf.μ) ≲ etaSize) := by
  obtain ⟨A,hA,H⟩ := broad_ordinary K Λ hK hΛ
  have h₁ (F : SignedFace K Λ) := (H F.broad minus F.face.a (-F.face.v)).1
  have h₂ (F : SignedFace K Λ) := (H F.broad minus F.face.a (-F.face.v)).2
  have hd {f : SignedFace K Λ → ℝ≥0∞} (h : ∀ F, f F ≤ ENNReal.ofReal (A*F.η)) : f ≲ etaSize :=
    dominated_eta hA.le h
  have hf (F : SignedFace K Λ) (i : Fin 7) := (Finset.single_le_sum
    (f := fun i => F.I.coords.firstNorms F.I.level (full F.I.slab) (F.I.first i))
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans (parts_le (h₂ F)).1
  have hS (F : SignedFace K Λ) := (parts_le (parts_le (h₁ F)).1).2
  refine ⟨fun i => ⟨hd fun F => ?_,hd fun F => ?_⟩,hd fun F => ?_,hd fun F => ?_,hd fun F => ?_,
    hd fun F => ?_,hd fun F => ?_,hd fun F => ?_,hd fun F => ?_,hd fun F => ?_,hd fun F => ?_⟩
  · have h := (parts_le (parts_le (parts_le (hf F i)).1).1).2
    rwa [PlaneEnergy.essentialS_eq _ (F.I.first_smooth i)] at h
  · exact (parts_le (parts_le (hf F i)).1).2
  · exact (parts_le (parts_le (parts_le (parts_le (h₁ F)).1).1).1).1
  · exact (parts_le (parts_le (parts_le (parts_le (h₁ F)).1).1).1).2
  · exact (parts_le (parts_le (parts_le (h₁ F)).1).1).2
  · exact (PlaneEnergy.essentialS_eq F.I.leaf F.I.length_dPtau.smooth).symm.trans_le
      (parts_le (parts_le (parts_le (parts_le (parts_le (parts_le (hS F)).1).1).1).1).1).2
  · exact (PlaneEnergy.essentialS_eq F.I.leaf F.I.length_Btau.smooth).symm.trans_le
      (parts_le (parts_le (parts_le (parts_le (hS F)).1).1).1).2
  · exact (PlaneEnergy.essentialS_eq F.I.leaf F.I.length_Bb.smooth).symm.trans_le
      (parts_le (parts_le (hS F)).1).2
  · exact (parts_le (parts_le (parts_le (h₁ F)).2).1).1
  · exact (parts_le (parts_le (parts_le (h₁ F)).2).1).2
  · exact (parts_le (parts_le (h₁ F)).2).2

end SignedFace

end Curvature.Optical.Buffer
