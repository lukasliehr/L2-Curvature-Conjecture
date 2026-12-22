import Curvature.Initial.CutoffData
import Curvature.Initial.ScalarAssembly
import Curvature.Initial.Inversion.Metric

/-!
# Fixed choices for the selected Cauchy inverse

Definition `st:fb091-1:selected-parameters`. The annulus witnesses are
the ones in the index p. The heat profile is fixed once, including
when the spectral cutoff is chosen separately. The separation integer
remains a parameter of a packet estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial
open Angular (Sphere Space)
open Annulus (Parameters CutoffInput)
open Inversion (Seed)
open ScalarAssembly (Frames Partitions)

structure FrequencyCutoff where
  ρ : Space → ℝ
  smooth : ContDiff ℝ ∞ ρ
  radial : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y
  range : ∀ x, ρ x ∈ Icc 0 1
  low : ∀ x, ‖x‖ ≤ 1 → ρ x = 0
  high : ∀ x, 2 ≤ ‖x‖ → ρ x = 1

def FrequencyCutoff.standard : FrequencyCutoff := by
  obtain ⟨hs,_,_,hr,hp⟩ := radial_cutoff (V := Space) one_pos one_lt_two
  refine ⟨fun x => 1 - radialCutoff 1 2 x,contDiff_const.sub hs,
    fun x y h => congrArg (1 - ·) (hr x y h),?_,?_,?_⟩
  · intro x
    exact ⟨sub_nonneg.mpr (hp x).1.2,sub_le_self _ (hp x).1.1⟩
  · intro x hx
    exact sub_eq_zero.mpr ((hp x).2.1 hx).symm
  · intro x hx
    rw [(hp x).2.2 hx,sub_zero]

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

structure SelectedParameters (p : Parameters A) where
  choices : CutoffData.Choices p
  spectral : Heat.Bands.Cutoff
  spatial : CutoffData.Spatial
  frames : Frames
  partitions : Partitions
  β : ℝ
  range : β ∈ Ioo (0:ℝ) (1/2)
  frequency : FrequencyCutoff

namespace SelectedParameters
variable (P : SelectedParameters p)

def dyadic : Dyadic := {P.choices.dyadic with cutoff := P.spectral}

theorem profile : P.dyadic.n = P.choices.dyadic.n ∧
    P.dyadic.cutoff = P.spectral ∧ Heat.Moments 64 P.dyadic.n :=
  ⟨rfl,rfl,P.choices.dyadic.moments⟩

theorem separation : ∃ L, P.partitions.valid L := exists_nat_ge _

def radius : ℝ := 3/2

def band (Λ : ℝ) := ScalarAssembly.band Λ 2

theorem dyadic_ratio (j : ℕ) :
    ScalarAssembly.shell (j+1) = {ξ : Space | ‖ξ‖ ∈ Ico ((2:ℝ)^j) (2 * 2^j)} := by
  rw [ScalarAssembly.shell,pow_succ']

theorem approximation : Inversion.Cutoff Inversion.χ₀ := Inversion.cutoff

def reference (D : CutoffInput p) (V : Seed) :=
  Inversion.Data D.g D.g V radius

def physical (D : CutoffInput p) (V : Seed) :=
  Inversion.Data D.h D.g V radius

theorem conventions (D : CutoffInput p) :
    D.g - D.g = 0 ∧
    Inversion.δ D.g D.g =
      Inversion.N (Inversion.defect (Inversion.G D.g)) + Inversion.N (Inversion.defect D.g) ∧
    Inversion.δ D.h D.g =
      Inversion.N (Inversion.defect (Inversion.G D.h)) + Inversion.N (Inversion.defect D.g) :=
  ⟨sub_self _,rfl,rfl⟩

end SelectedParameters
end Curvature.Initial
