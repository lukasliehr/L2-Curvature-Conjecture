import Curvature.Heat.Profile
import Curvature.Heat.Bands.Cutoff

/-!
# Common profile and cutoff for the initial graphs

Definition 48.2 (`st:initial-dyadic:profile-def`). The choice has
no leaf or direction argument. All instances in the heat calculus
use the same underlying function and the same radial cutoff.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Initial
open Heat

structure Dyadic where
  n : ℝ → ℝ
  moments : Moments 64 n
  cutoff : Bands.Cutoff

namespace Dyadic
variable (D : Dyadic)

theorem exists_for (C : Bands.Cutoff) : ∃ D : Dyadic, D.cutoff = C := by
  obtain ⟨n,h⟩ := profile_exists 64
  exact ⟨⟨n,h,C⟩,rfl⟩

def profiles : Profiles := ⟨64,by decide,D.n,D.moments⟩
def m := Profile.band D.n
def previous := Profile.previous D.n

theorem common :
    D.profiles.N = 64 ∧ D.profiles.n = D.n ∧
    D.previous = Profile.dilate D.n (-1) ∧
    D.m = D.profiles.n - D.previous ∧
    ContDiff ℝ ∞ D.cutoff.χ ∧ AntitoneOn D.cutoff.χ (Ici 0) ∧
    (∀ r ∈ Icc (0:ℝ) 1, D.cutoff.χ r = 1) ∧
    (∀ r ∈ Ici (2:ℝ), D.cutoff.χ r = 0) ∧
    (∀ x, D.cutoff.χF x = D.cutoff.χ ‖x‖) :=
  ⟨rfl,rfl,(Profile.previous_eq _).symm,rfl,D.cutoff.profile,D.cutoff.antitone,
    fun _ hr => D.cutoff.profile_one hr.1 hr.2,fun _ hr => D.cutoff.profile_zero hr,
    D.cutoff.radial_eq⟩

end Dyadic
end Curvature.Initial
