import Curvature.Harmonic.Difference

/-!
# Scalar Sobolev representatives and ordered jets

For `sc:harmonic:ricci-flat-smooth`, pass between multi-indices on L²
classes and ordered derivatives of representatives. Restriction then
identifies the derivatives on each open set of agreement.
-/

open Filter MeasureTheory
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates.Difference

open Sobolev (HasWeakDeriv)
open Weighted (vol)

variable {m : ℕ} {f : Scalar} {F : Fin 3 → Scalar} {J : Fin 3 → Fin 3 → Scalar}

/-- Any order of the coordinate directions may be used. -/
theorem Regular.word (hf : Regular m f) (w : List (Fin 3)) (hw : w.length ≤ m) :
    ∃ g : Scalar, MemLp g 2 volume ∧ HasWeakDeriv volume ⊤ (w.map axis) f g := by
  have hp := Sobolev.coordinateDirections_perm w
  have hd : Sobolev.multiplicity w ∈ Sobolev.indices 3 m := by
    rw [Sobolev.mem_indices, ← Sobolev.coordinateDirections_length, ← hp.length_eq,
      List.length_map]
    exact hw
  obtain ⟨g,hg⟩ := hf.partials _ hd
  exact ⟨g,Lp.memLp g,(HasWeakDeriv.perm hg hp.symm).congr
    (ae_restrict_of_ae hf.mem.coeFn_toLp) EventuallyEq.rfl⟩

theorem regular_of_words (hf : MemLp f 2 volume)
    (hw : ∀ w : List (Fin 3), w.length ≤ m →
      ∃ g : Scalar, MemLp g 2 volume ∧ HasWeakDeriv volume ⊤ (w.map axis) f g) :
    Regular m f := by
  refine ⟨hf,fun α hα => ?_⟩
  have hp := Sobolev.coordinateDirections_perm (Mixed.word α)
  rw [Mixed.multiplicity_word] at hp
  have hd : (Mixed.word α).length ≤ m := by
    rw [← List.length_map (f := Sobolev.axis), hp.length_eq, Sobolev.coordinateDirections_length]
    exact Sobolev.mem_indices.mp hα
  obtain ⟨g,hg,hdg⟩ := hw _ hd
  exact ⟨hg.toLp _, (hdg.perm hp).congr (ae_restrict_of_ae hf.coeFn_toLp.symm)
    (ae_restrict_of_ae hg.coeFn_toLp.symm)⟩

theorem Regular.step (hf : Regular (m+1) f) (a : Fin 3) :
    ∃ g : Scalar, Regular m g ∧ HasWeakDeriv volume ⊤ [axis a] f g := by
  obtain ⟨g,hg,hd⟩ := hf.word [a] (by simp)
  refine ⟨g, regular_of_words hg (fun w hw => ?_), hd⟩
  obtain ⟨u,hu,hu'⟩ := hf.word (a :: w) (by simpa using hw)
  exact ⟨u,hu,hd.of_append hu'⟩

/-- Use a single choice of first derivative in every second-derivative
identity, with the newest derivative in the first slot. -/
theorem Regular.jet₂ (hf : Regular (m+2) f) :
    ∃ F J, Jet₂ f F J ∧ (∀ a, Regular (m+1) (F a)) ∧ ∀ a b, Regular m (J a b) := by
  choose F hF hd using hf.step
  choose J hJ hd' using fun a b => (hF b).step a
  exact ⟨F,J,⟨hf.mem,fun a => (hF a).mem,fun a b => (hJ a b).mem,hd,hd'⟩,hF,hJ⟩

theorem Jet₂.regular (w : Jet₂ f F J) : Regular 2 f := by
  refine regular_of_words w.mem ?_
  rintro (_ | ⟨b,_ | ⟨a,_ | ⟨c,l⟩⟩⟩) hl
  · exact ⟨f,w.mem,HasWeakDeriv.refl (w.weak₁ 0).source⟩
  · exact ⟨_,w.first b,w.weak₁ b⟩
  · exact ⟨_,w.second a b,(w.weak₁ b).append (w.weak₂ a b)⟩
  · simp at hl

/-- Restricted a.e. equality of the source identifies both derivative
arrays. No representative is prescribed away from the open subset. -/
theorem Jet₂.agree {Ω V : Region₃} {g : X 3 → Mat 3} {H : X 3 → Jet 3}
    {K : X 3 → Fin 3 → Jet 3} (w : Jet₂ f F J) (hg : OrderedJets Ω g H K)
    (hV : V ≤ Ω) (i j : Fin 3) (he : f =ᵐ[vol V] fun x => g x i j) :
    (∀ a, F a =ᵐ[vol V] fun x => H x a i j) ∧
      ∀ a b, J a b =ᵐ[vol V] fun x => K x a b i j := by
  constructor
  · exact fun a => ((w.weak₁ a).restrict le_top).eq_of_source
      (((hg.weak₁ a).restrict hV).postcomp (coord i j)) he
  · intro a b
    have hu := ((w.weak₁ b).append (w.weak₂ a b)).perm (List.Perm.swap _ _ [])
    exact (hu.restrict le_top).eq_of_source (((hg.weak₂ a b).restrict hV).postcomp (coord i j)) he

end Curvature.RicciCoordinates.Difference
