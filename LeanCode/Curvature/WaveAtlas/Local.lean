import Curvature.WaveAtlas.Local.Center
import Curvature.WaveAtlas.Local.Pair

/-!
# Local comparison of normal maps

Lemma 132.23 (`st:fd203-3:local`). The exit estimate supplies
the larger window in the original coordinates. Pulling the two
normal metrics onto that window gives equal initial forms, hence
equal initial jets. At its center the common time margin depends
only on r, Λ, T and J, with no minimum over an overlap or family.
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

open scoped Curvature.WaveAtlas.Local
namespace PatchFamily
open Local
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {r R Λ M T J : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    (Q : PatchFamily P C T J)


theorem local_pull (α : A) (i : L.Patches) {U : Set X} (H : Label (Q.patch α i) U)
    {ξ : OpenPartialHomeomorph Y X} (hξ : ξ ∈ maximalAtlas S ∞ Y)
    {t : ℝ} {x : Y} (ht : t ∈ Ioo (-T) T) (hx : x ∈ ξ.source) (hm : ξ x ∈ U)
    (he : ∀ y ∈ U, H.e y = L.θ i (ξ.symm y))
    (u v : TangentSpace A₄ (t,x)) :
    let F := spacetime ∘ labels ξ
    metric (Q.G α i) (Q.local_map α i (t,x))
      (mvfderiv A₄ (Q.local_map α i) (t,x) u) (mvfderiv A₄ (Q.local_map α i) (t,x) v) =
    metric H.g (point t (ξ x))
      (mvfderiv A₄ F (t,x) u) (mvfderiv A₄ F (t,x) v) := by
  intro F
  have hp : (t,x) ∈ (labels ξ).source := ⟨trivial,hx⟩
  have hF : ContMDiffAt A₄ D₄ ∞ F (t,x) :=
    (spacetime.contDiff.contDiffAt.contMDiffAt).comp _ (contMDiffAt_of_mem_maximalAtlas (labels_mem hξ) hp)
  have hc : F (t,x) ∈ Einstein.NormalFlow.slab T U :=
    Einstein.NormalFlow.point_mem.mpr ⟨ht,hm⟩
  have hh : Q.local_map α i =ᶠ[𝓝 (t,x)] H.chart ∘ F := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (ξ.open_source.mem_nhds hx),
      (ξ.continuousAt hx |>.comp continuousAt_snd).preimage_mem_nhds (H.open_base.mem_nhds hm)]
      with p hp' hU
    change (Q.patch α i).Z (p.1,L.θ i p.2) = H.chart (point p.1 (ξ p.2))
    rw [H.chart_point,he (ξ p.2) hU,ξ.left_inv hp']
  have hd := mfderiv_comp (t,x) ((H.pullback.contDiffAt hc).differentiableAt
    (by simp)).mdifferentiableAt (hF.mdifferentiableAt (by simp))
  rw [← hh.mfderiv_eq (I := A₄) (I' := D₄),mfderiv_eq_fderiv] at hd
  have hc' : point t (ξ x) ∈ Einstein.NormalFlow.slab T U := hc
  rw [H.pullback.metric _ hc',hh.eq_of_nhds]
  unfold mvfderiv
  rw [hd]
  rfl

theorem local_compare (hc : Flow.c Λ*T ≤ r/32) (α : A) (i j : L.Patches)
    {t : ℝ} {x : Y} (hi : x ∈ L.U i) (hj : x ∈ L.U j)
    (ht : |t| < width r Λ T J) (u v : TangentSpace A₄ (t,x)) :
    metric (Q.G α i) (Q.local_map α i (t,x))
      (mvfderiv A₄ (Q.local_map α i) (t,x) u) (mvfderiv A₄ (Q.local_map α i) (t,x) v) =
    metric (Q.G α j) (Q.local_map α j (t,x))
      (mvfderiv A₄ (Q.local_map α j) (t,x) u) (mvfderiv A₄ (Q.local_map α j) (t,x) v) := by
  obtain ⟨D⟩ := P.exit α i j hi hj
  let ξ := Exit.shifted (L.θ i) x
  have hξ : ξ ∈ maximalAtlas S ∞ Y := Exit.shifted_atlas (L.θ_atlas i) x
  have hx : x ∈ ξ.source := hi.1
  have h₀ : ξ x = 0 := sub_self _
  have hm : ξ x ∈ D.e.source := by
    rw [h₀,D.source]
    exact mem_ball_self (mul_pos (by norm_num) (radius_pos L.r_mem.1 P.lower))
  have hh : (left Q hc α D).g (point t 0) = (right Q hc α D).g (point t 0) := by
    refine center (left Q hc α D) (right Q hc α D) L.r_mem.1 D.source ?_ ?_ ht
    · intro y hy w
      rw [(left_forms Q hc α D hy).1]
      exact (Exit.shifted_comparison (L.θ_atlas i) x
        ((P.controlled α).chart_comparison i) y (D.left_target y hy) w).1
    · intro y hy
      obtain ⟨h₁,h₂⟩ := left_forms Q hc α D hy
      obtain ⟨h₃,h₄⟩ := right_forms Q hc α D hy
      exact ⟨h₁.trans h₃.symm,h₂.trans h₄.symm⟩
  have hT := abs_lt.mp (ht.trans Q.width_bounds.2)
  have hl := Q.local_pull α i (left Q hc α D) hξ hT hx hm
    (fun _ hy => left_label Q hc α D hy) u v
  have hr := Q.local_pull α j (right Q hc α D) hξ hT hx hm
    (fun _ hy => right_label Q hc α D hy) u v
  refine hl.trans (Eq.trans ?_ hr.symm)
  rw [h₀]
  simp only [metric,RicciCoordinates.field,hh]

end PatchFamily
end Curvature.WaveAtlas
