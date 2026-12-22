import Curvature.Registration.ReversedPrefix.Graphs
import Curvature.Registration.EndModel.Zero

/-!
# Reversed matching with Euclidean labels

Step 2 of `st:fd094-1:comparison`. The physical initial face becomes
the terminal face of the reversed slab. Its second form changes sign,
as does the second form of the reflected model. Pull both forms through
the very same label diffeomorphism and apply the small graph theorem.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Column.Reversed

open Registration
open Harmonic (X)
open Temporal (Leaf)
open SmallGraph (acceleration openCylinder)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)
local notation "D₄" => 𝓘(ℝ,Target)

def labels : OpenPartialHomeomorph X X := OpenPartialHomeomorph.ofSet (ball 0 5) isOpen_ball

theorem labels_atlas : labels ∈ maximalAtlas S ∞ X := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨contMDiffOn_id,contMDiffOn_id⟩

variable {G : Target → Chart.Form Target}

private theorem terminal_form {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    (C : EndModel.Cylinder 1 1 G) (e : X ≃ₘ^∞⟮S,S⟯ N)
    {k : BilinearField S N} {l : BilinearField S X}
    {L : BilinearField D₄ (openCylinder 1)}
    (he : inducedField S S e k = l)
    (hl : ∀ x ∈ ball (0:X) 5, ∀ u v : X, inducedField S D₄ C.reference.zeroLevel L x u v =
      l x u v) :
    ∀ q ∈ (IsometricPullback.chart e.symm labels).source,
      inducedField S D₄ (C.reference.zeroLevel ∘ IsometricPullback.chart e.symm labels) L q =
        k q := by
  intro q hq
  have hx : e.symm q ∈ ball (0:X) 5 := hq
  have hm := C.zero_mem ((mem_ball_zero_iff.mp hx).trans (by norm_num))
  have hd := (C.reference.zeroLevel_smooth.contMDiffAt
    (C.reference.zeroDomain_open.mem_nhds hm)).mdifferentiableAt (by simp)
  have heq : inducedField S D₄ C.reference.zeroLevel L (e.symm q) = l (e.symm q) := by
    ext v w
    exact hl _ hx v w
  refine Eq.trans ?_ (congrFun (IsometricPullback.symm e he) q)
  change inducedField S D₄ (C.reference.zeroLevel ∘ e.symm) L q = _
  ext v w
  rw [inducedField_apply,inducedField_apply,← heq,inducedField_apply,
    mfderiv_comp _ hd (e.symm.mdifferentiable (by simp) _)]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace TimeCut.Half M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {J : Time.Domain} {g : BilinearField I M} {t : M → ℝ} {F : ℝ × X → M}
    {b : ℝ} {γ : BilinearField S X}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {h : Physical I g J t F 0 b γ} {g₀ k₀ : X → Chart.Form X}

/-- The full small-graph conclusion on the reversed slab, with the
terminal chart and its identification with the original labels. -/
theorem graphs (hs : h.Smooth) (hz : h.Vacuum)
    (hl : ∀ p, lapse I g t p ≤ 1) (ha : ∀ p, Real.sqrt (g p (acceleration h p) (acceleration h p)) ≤ 1)
    (ht : b ≤ SmallGraph.delta 1 (1/100) 1 1)
    (C : EndModel.Cylinder 1 1 G) (hb : EndModel.Base G g₀ k₀)
    (hg : ∀ x ∈ ball (0:X) 5, ∀ u v : X, h.param.metric 0 x u v = g₀ x u v)
    (hk : ∀ x ∈ ball (0:X) 5, ∀ u v : X, h.param.second h.space 0 x u v = k₀ x u v) :
    WaveHit.graphs h G 1 labels := by
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  let c : J := ⟨b,h.interval.ge (right_mem_Icc.mpr h.lt.le)⟩
  let E := h.reverse.slice c
  let e := IsometricPullback.chart E.symm labels
  refine ⟨c,e,rfl,?_,?_,?_⟩
  · have hl' (p : M) : lapse I g (h.reflection.clock t) p ≤ 1 :=
      (h.reverse_lapse p).trans_le (hl p)
    have ha' (p : M) : Real.sqrt (g p (acceleration h.reverse p) (acceleration h.reverse p)) ≤ 1 := by
      rw [h.reverse_acceleration]
      exact ha p
    obtain ⟨h₁,h₂⟩ := h.reverse_terminal c rfl
    have hat := IsometricPullback.chart_atlas E.symm labels_atlas
    refine SmallGraph.small_graphs C.height (by norm_num : (0:ℝ) < 1/100) zero_le_one le_rfl
      (h.reverse_smooth hs) (h.reverse_vacuum hz) (c := c) rfl ht hl' ha'
      C.lorentz C.orient C.future (fun q => C.space q q.property) C.vacuumField
      C.model.norm C.inverse C.derivative C.model.close C.model.row C.lower hat rfl
      (terminal_form C E h₁ ?_) (terminal_form C E h₂ ?_)
    · intro x hx u v
      exact (C.first_form hb ((mem_ball_zero_iff.mp hx).trans (by norm_num)) u v).trans
        (hg x hx u v).symm
    · intro x hx u v
      exact (C.second_form hb ((mem_ball_zero_iff.mp hx).trans (by norm_num)) u v).trans
        (congrArg Neg.neg (hk x hx u v).symm)
  · change labels.source = E ⁻¹' (E.symm ⁻¹' labels.source)
    ext z
    simp
  · intro z _
    exact congrArg labels (E.symm_apply_apply z)

end Curvature.Exterior.Column.Reversed
