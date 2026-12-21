import Curvature.Registration.SmallGraph.Model
import Curvature.Registration.SmallGraph.Acceleration
import Curvature.Registration.SmallGraph.Bounds
import Curvature.Registration.SmallGraph.Continuation

/-!
# Propagating the small graph margins

Steps 2 and 3 of Lemma 1.23. The two closed inequalities on a
branch give all four crossing bounds. The estimates on normal
segments supply strict inequalities even on the rim, so the
continuation argument applies from any terminal branch.

See `st:fe001-1:graphs`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {P : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Target P] [IsManifold D₄ ∞ P]

variable {h : Physical I g J t F 0 T γ} {c : J} {R : Reference P}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}

namespace SmallGraph

open Sobolev (axis)

variable {d : Setting h c R} {f : Registered d} {a B A ε b : ℝ} {pstar : X → M}
    {ψ : Model → M} {η : Model → ℝ}

namespace Control
variable (ctrl : Control f a ε A B pstar)
    (br : Branch I g t f.Y R.G R.ν d.U₁ (margin f a) pstar b T ψ η)
include ctrl br

theorem bounds :
    Registration.Bounds I g t f.Y R.G R.ν d.Q₁ 4 4 ψ (graphDomain b T (radius 4 5 T)) := by
  refine ⟨by norm_num,by norm_num,fun _ _ => ctrl.lapse _,?_,
    fun _ hz => ctrl.speed (br.toGraph.atPoint hz) (br.margin hz),?_⟩
  · intro z hz
    have hm := d.subV (br.toGraph.atPoint hz).mem
    exact Bounds.boost (ctrl.row _ (ctrl.base _ hm) rfl) (ctrl.close _ hm)
      (br.margin hz).1 (R.isMetricOn.invertible _ hm) (ctrl.inverse _ hm)
      (R.isMetricOn.symm _ hm)
  · intro z hz
    apply ctrl.inner _ (br.margin hz).2
    rw [br.value _ hz,Einstein.spacePart_point]
    have hx : ‖z.2‖ < radius 4 5 T z.1 := hz.2
    unfold radius at hx
    linarith [hz.1.2]

theorem estimates {z : Model} (hz : z ∈ graphDomain b T (radius 4 5 T)) :
    ‖pushedNormal I g t f.Y (ψ z) - axis 0‖ ≤ rate A B * (T-z.1) ∧
      |f.Y (ψ z) 0| ≤ 2*(T-z.1) := by
  have hc := Crossing.normal_line h d.smooth f.solution.smooth f.solution.extensions d.axis
    (br.radius_data ctrl.radius_pos) (by norm_num : (4:ℝ) < 5) br.toGraph (ctrl.bounds br) hz
  let x := h.param.label (ψ z)
  have he : F (z.1,x) = ψ z := hc.1
  obtain ⟨W,hw,hm⟩ := br.registration
  have hu (s) (hs : s ∈ Icc z.1 T) : F (s,x) ∈ W ∩ margin f a := by
    have hh := hc.2 s hs
    rw [← show ψ (s,spatial f.Y (F (s,x))) = F (s,x) from hh.2.1]
    exact ⟨hm hh.1,br.margin hh.1⟩
  have htop : f.Y (F (T,x)) 0 = 0 ∧ pushedNormal I g t f.Y (F (T,x)) = axis 0 := by
    have hh := hc.2 T (right_mem_Icc.mpr hz.1.2)
    have ht : ‖spatial f.Y (F (T,x))‖ < 4 := by
      have hh' : ‖spatial f.Y (F (T,x))‖ < radius 4 5 T T := hh.1.2
      simpa [radius] using hh'
    have hq : F (T,x) = pstar (spatial f.Y (F (T,x))) :=
      hh.2.1.symm.trans (br.top _ ht)
    exact hq.symm ▸ ctrl.top _ ht
  have hh := registered_line_bounds h f hw (u := z.1) (x := x)
    ⟨br.lower.1.trans hz.1.1.le,hz.1.2⟩ (fun s hs => (hu s hs).1)
    ctrl.acc ctrl.lapse ctrl.bounded (fun s hs => (hu s hs).2.1)
    (fun s hs _ => ctrl.orthogonal (hw.atPoint _ (hu s hs).1) (hu s hs).2)
    ctrl.inverse ctrl.entries htop.1 htop.2
  rwa [he] at hh

theorem rim {φ : Model → M} {κ : Model → ℝ} (hc : Crossing.Conclusion f 4 5 b 4 4 ψ η φ κ)
    (x : X) (hx : x ∈ Metric.closedBall (0:X) (radius 4 5 T b)) : φ (b,x) ∈ strict f a := by
  let u := fun p => ‖pushedNormal I g t f.Y p - axis 0‖
  let v := fun p => |f.Y p 0|
  have hu : Continuous u := ((h.pushedNormal_continuous f.solution.smooth).sub continuous_const).norm
  have hv : Continuous v :=
    ((EuclideanSpace.proj (0:Fin 4) : Target →L[ℝ] ℝ).continuous.comp f.solution.smooth.continuous).abs
  have hlim := hc.limit x hx
  have hi : ∀ᶠ s in 𝓝[>] b, u (ψ (s,x)) ≤ rate A B * (T-b) ∧
      v (ψ (s,x)) ≤ 2*(T-b) := by
    filter_upwards [Ioc_mem_nhdsGT br.lower.2] with s hs
    have he := ctrl.estimates br (Crossing.column_mem (br.radius_data ctrl.radius_pos) hx hs)
    have hn : 0 ≤ rate A B := by linarith [rate_lower ctrl.acc ctrl.one]
    exact ⟨he.1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1.le T) hn),
      he.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1.le T) (by norm_num))⟩
  have h₁ := le_of_tendsto (hu.continuousAt.tendsto.comp hlim) (hi.mono fun _ hr => hr.1)
  have h₂ := le_of_tendsto (hv.continuousAt.tendsto.comp hlim) (hi.mono fun _ hr => hr.2)
  have hh := strict_bounds ctrl.height ctrl.error ctrl.acc ctrl.one h.lt ctrl.short
    (Ico_subset_Icc_self br.lower) h₁ h₂ le_rfl
  exact ⟨hh.1,hh.2.1⟩

omit br in
theorem propagate (hstart : ∃ b ψ η,
    Branch I g t f.Y R.G R.ν d.U₁ (margin f a) pstar b T ψ η) :
    ∃ ψ η φ κ, Branch I g t f.Y R.G R.ν d.U₁ (margin f a) pstar 0 T ψ η ∧
      Crossing.Conclusion f 4 5 0 4 4 ψ η φ κ ∧
      MapsTo φ (Crossing.edgeDomain 0 T (radius 4 5 T)) (margin f a) ∧
      ∀ x : X, ‖x‖ < 4 → φ (T,x) = pstar x :=
  continuation f ctrl.radius_pos (strict_open f a) strict_subset hstart
    (fun _ _ _ => ctrl.bounds) (fun _ _ _ _ _ br' hh => ctrl.rim br' hh)

end Control
end SmallGraph
end Curvature.Registration
