import Curvature.Harmonic.Localization.Products
import Curvature.Harmonic.Localization.Regular
import Curvature.Harmonic.Localization.Delta
import Curvature.Sobolev.LocalSmoothness.Cutoff

/-!
# Localizing the weak harmonic metric

Steps 1–2 of `sc:harmonic:ricci-flat-smooth`. The two product rules
apply to the same first-derivative representatives. All products vanish
outside the support of the cutoff, even for an arbitrary choice of the
representatives there.
-/

open MeasureTheory Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates.Difference

open Sobolev (HasWeakDeriv LocalSquare)

variable {η f : Scalar} {F : Fin 3 → Scalar} {J : Fin 3 → Fin 3 → Scalar} {Ω : Region₃}

theorem part_smooth (hη : ContDiff ℝ ∞ η) (a : Fin 3) : ContDiff ℝ ∞ (part a η) :=
  (hη.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const

theorem part_compact (hk : HasCompactSupport η) (a : Fin 3) : HasCompactSupport (part a η) :=
  hk.fderiv_apply ℝ (axis a)

theorem part_tsupport (η : Scalar) (a : Fin 3) : tsupport (part a η) ⊆ tsupport η :=
  tsupport_fderiv_apply_subset ℝ (axis a)

theorem cutoffSecond_zero (η f : Scalar) (F : Fin 3 → Scalar) (J : Fin 3 → Fin 3 → Scalar)
    (a b : Fin 3) {x : X 3} (hx : x ∉ tsupport η) :
    cutoffSecond η f F J a b x = 0 := by
  have hp (i : Fin 3) : x ∉ tsupport (part i η) := fun h => hx (part_tsupport η i h)
  have hp' : x ∉ tsupport (part a (part b η)) := fun h => hp b (part_tsupport _ a h)
  simp only [cutoffSecond, image_eq_zero_of_notMem_tsupport hx,
    image_eq_zero_of_notMem_tsupport (hp a), image_eq_zero_of_notMem_tsupport (hp b),
    image_eq_zero_of_notMem_tsupport hp', zero_mul, add_zero]

/-- Compact localization from the open set to the whole space. The second
derivative is taken by differentiating each term of the first product. -/
theorem cutoff_jet₂ (hf : LocalSquare Ω f) (hF : ∀ a, LocalSquare Ω (F a))
    (hJ : ∀ a b, LocalSquare Ω (J a b))
    (hd : ∀ a, HasWeakDeriv volume Ω [axis a] f (F a))
    (hd' : ∀ a b, HasWeakDeriv volume Ω [axis a] (F b) (J a b))
    (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (hs : tsupport η ⊆ (Ω : Set (X 3))) :
    Jet₂ (fun x => η x * f x) (cutoffFirst η f F) (cutoffSecond η f F J) := by
  have hs' (a) := (part_tsupport η a).trans hs
  have hs'' (a b) := (part_tsupport (part b η) a).trans (hs' b)
  refine ⟨hf.cutoff hη hk hs, fun a => ?_, fun a b => ?_, fun a => ?_, fun a b => ?_⟩
  · exact ((hF a).cutoff hη hk hs).add
      (hf.cutoff (part_smooth hη a) (part_compact hk a) (hs' a))
  · exact (((hJ a b).cutoff hη hk hs).add
      ((hF b).cutoff (part_smooth hη a) (part_compact hk a) (hs' a))).add
      (((hF a).cutoff (part_smooth hη b) (part_compact hk b) (hs' b)).add
        (hf.cutoff (part_smooth (part_smooth hη b) a)
          (part_compact (part_compact hk b) a) (hs'' a b)))
  · exact (hd a).compact_product hf (hF a) hη hk hs
  · exact ((hd' a b).compact_product (hF b) (hJ a b) hη hk hs).add
      ((hd a).compact_product hf (hF a) (part_smooth hη b) (part_compact hk b) (hs' b))

theorem Jet₂.cutoff (w : Jet₂ f F J) (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) :
    Jet₂ (fun x => η x * f x) (cutoffFirst η f F) (cutoffSecond η f F J) :=
  cutoff_jet₂ (Ω := ⊤) (fun S _ _ => w.mem.restrict S)
    (fun a S _ _ => (w.first a).restrict S) (fun a b S _ _ => (w.second a b).restrict S)
    w.weak₁ w.weak₂ hη hk (subset_univ _)

/-- Start the regularity induction on the nine scalar components. -/
theorem cutoff_regular {g : X 3 → Mat 3} {H : X 3 → Jet 3} {K : X 3 → Fin 3 → Jet 3}
    (w : OrderedJets Ω g H K) (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (hs : tsupport η ⊆ (Ω : Set (X 3))) (i j : Fin 3) :
    Regular 2 (fun x => η x * g x i j) := by
  refine (cutoff_jet₂ (Ω := Ω) (f := fun x => g x i j) (F := fun a x => H x a i j)
    (J := fun a b x => K x a b i j) ?_ (fun a => ?_) (fun a b => ?_) (fun a => ?_)
    (fun a b => ?_) hη hk hs).regular
  · exact fun S hS hc => (w.value S hS hc).continuousLinearMap_comp (coord i j)
  · exact fun S hS hc => (w.first a S hS hc).continuousLinearMap_comp (coord i j)
  · exact fun S hS hc => (w.second a b S hS hc).continuousLinearMap_comp (coord i j)
  · exact (w.weak₁ a).postcomp (coord i j)
  · exact ((w.weak₁ b).of_append ((w.weak₂ a b).perm (List.Perm.swap _ _ []))).postcomp
      (coord i j)

end Curvature.RicciCoordinates.Difference
