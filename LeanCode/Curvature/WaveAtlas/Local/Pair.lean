import Curvature.WaveAtlas.Local.Agreement
import Curvature.WaveAtlas.Exit

/-!
# The two normal cylinders on a single spatial neighborhood

The buffer estimates for `st:fd203-3:local` use the original
chart domains. No uniform radius inside the smaller overlap
is required. Each cutoff equals one at the relevant initial label.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime spacePart metric Sym)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

namespace Local

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {r R Λ M T J : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    (Q : PatchFamily P C T J)
    (hc : Flow.c Λ*T ≤ r/32) (α : A) {i j : L.Patches} {x : Y}
    (D : Exit.Data L i j x Λ)

private theorem stays (y : X) (i : L.Patches)
    (hy : ∀ z, ‖z-y‖ < r/8 → z ∈ Domains.Ω r R i)
    {t : ℝ} (ht : t ∈ Ioo (-T) T)
    (hc : Flow.c Λ*T ≤ r/32) :
    (Q.patch α i).Y (t,y) ∈ Domains.Ω r R i := by
  apply hy
  refine ((Q.patch α i).Y_displacement ht y).trans_lt ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le (sq_nonneg _))
    (by linarith [L.r_mem.1])

def left (Q : PatchFamily P C T J) (hc : Flow.c Λ*T ≤ r/32) (α : A)
    (D : Exit.Data L i j x Λ) : Label (Q.patch α i) D.e.source where
  e := (Homeomorph.addRight (L.θ i x)).toOpenPartialHomeomorph.restrOpen D.e.source D.e.open_source
  source := univ_inter _
  smooth := (contDiff_id.add contDiff_const).contDiffOn
  inverse := (contDiff_id.sub contDiff_const).contDiffOn
  openSet := (Domains.Ω r R i).isOpen
  inside _ ht y hy := stays Q α _ i (D.left y hy) ht hc

def right (Q : PatchFamily P C T J) (hc : Flow.c Λ*T ≤ r/32) (α : A)
    (D : Exit.Data L i j x Λ) : Label (Q.patch α j) D.e.source where
  e := D.e
  source := rfl
  smooth := D.smooth
  inverse := D.inverse
  openSet := (Domains.Ω r R j).isOpen
  inside _ ht y hy := stays Q α _ j (D.right y hy) ht hc

theorem left_apply (y : X) : (left Q hc α D).e y = y + L.θ i x := rfl

theorem right_apply (y : X) : (right Q hc α D).e y = D.e y := rfl

theorem left_label {y : X} (hy : y ∈ D.e.source) :
    (left Q hc α D).e y = L.θ i ((Exit.shifted (L.θ i) x).symm y) :=
  ((L.θ i).right_inv (D.left_target y hy)).symm

theorem right_label {y : X} (hy : y ∈ D.e.source) :
    (right Q hc α D).e y = L.θ j ((Exit.shifted (L.θ i) x).symm y) :=
  D.transition y hy

theorem left_forms {y : X} (hy : y ∈ D.e.source) :
    (left Q hc α D).spatialMetric (0,y) =
      Curvature.Atlas.coefficients (Exit.shifted (L.θ i) x) (P.g α) y ∧
    NormalFoliation.k (left Q hc α D).n (left Q hc α D).productMetric (0,y) =
      Curvature.Atlas.coefficients (Exit.shifted (L.θ i) x) (P.k α) y := by
  apply (left Q hc α D).initial_forms (Exit.shifted_atlas (L.θ_atlas i) x) (L.θ_atlas i)
    (fun z hz => D.left_target z hz) (fun z hz => (L.θ i).map_target (D.left_target z hz))
    (fun _ hz => left_label Q hc α D hz) _ hy
  intro z hz
  have hh := D.left z hz (z+L.θ i x) (by rw [sub_self,norm_zero]; linarith [L.r_mem.1])
  exact C.agree _ _ _ (Domains.Ω_sub L.r_mem.1 R i hh)

theorem right_forms {y : X} (hy : y ∈ D.e.source) :
    (right Q hc α D).spatialMetric (0,y) =
      Curvature.Atlas.coefficients (Exit.shifted (L.θ i) x) (P.g α) y ∧
    NormalFoliation.k (right Q hc α D).n (right Q hc α D).productMetric (0,y) =
      Curvature.Atlas.coefficients (Exit.shifted (L.θ i) x) (P.k α) y := by
  apply (right Q hc α D).initial_forms (Exit.shifted_atlas (L.θ_atlas i) x) (L.θ_atlas j)
    (fun z hz => D.left_target z hz) (fun z hz => D.labels _ hz)
    (fun _ hz => right_label Q hc α D hz) _ hy
  intro z hz
  have hh := D.right z hz (D.e z) (by rw [sub_self,norm_zero]; linarith [L.r_mem.1])
  exact C.agree _ _ _ (Domains.Ω_sub L.r_mem.1 R j hh)

end Local
end Curvature.WaveAtlas
