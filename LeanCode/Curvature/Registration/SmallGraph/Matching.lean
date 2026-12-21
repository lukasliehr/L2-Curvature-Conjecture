import Curvature.Registration.SmallGraph.Data

/-!
# Reduction of the small graph lemma to geometric matching

For `st:fe001-1:graphs` shrink the geometric isometry to the preimage
of the inner cylinder. All pointwise control assumptions and the
registered branch at the terminal cap then follow from the physical
and model bounds.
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

open Metric
open Einstein (point spacePart)

variable {e : OpenPartialHomeomorph (Leaf J t c) X}

theorem matched_cap (f : Registered d) (ha : 0 < a) (hv : R.V = cylinder a 6)
    (he : e.target = ball 0 5) (hu : d.U₁ = cylinder (3*a/4) 5)
    (hk : d.base = terminalBase e) (hψ : d.ψ = R.zeroLevel ∘ e)
    (hr : ∀ y ∈ R.V, y 0 = 0 → ∀ w, R.G y (axis 0) w = -w 0)
    {W : Set M} {Φ : M → P}
    (hi : IsometryOn I D₄ g R.g W Φ) (hm : MapsTo Φ W R.y.source)
    (hf : ∀ p ∈ W, ∀ v, h.orientation.future p v → R.o.future (Φ p) (mfderiv I D₄ Φ p v))
    (hw : ∀ x ∈ closedBall (0:X) 4, (e.symm x).val ∈ W)
    (hx : ∀ q ∈ e.source, q.val ∈ W → Φ q.val = R.zeroLevel (e q) ∧
      mfderiv I D₄ Φ q.val (normal I g t q.val) = R.T (Φ q.val)) :
    Cap f (fun x => (e.symm x).val) := by
  letI : SecondCountableTopology (Leaf J t c) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨_,hs,hc,hq,_⟩ := terminal_plateau he
  let W' := W ∩ (R.y ∘ Φ) ⁻¹' d.U₁
  have ho : IsOpen W' :=
    (R.smooth.continuousOn.comp hi.smooth.continuousOn hm).isOpen_inter_preimage hi.openSet d.open₁
  have hy (x) (hx : x ∈ closedBall (0:X) 4) : d.target (e.symm x) = point 0 x := by
    have hh : x ∈ e.target := by rw [he]; exact closedBall_subset_ball (by norm_num) hx
    rw [Setting.target,hψ,Function.comp_apply,Function.comp_apply,
      R.zeroLevel_chart (maps_zero ha hv he (e.map_target hh)),e.right_inv hh]
  have hp (q) (hb : q ∈ d.base) (hw : q.val ∈ W) :
      Φ q.val = d.ψ q ∧ mfderiv I D₄ Φ q.val (normal I g t q.val) = R.T (Φ q.val) := by
    rw [hψ]
    exact hx _ (hs (hk ▸ hb)) hw
  rw [← hk] at hq
  refine cap_of_matching f (hi.restrict ho inter_subset_left) (fun _ hx => hm hx.1)
    (fun _ hx => hx.2) (fun p hx => hf p hx.1) (fun q hb hx => hp q hb hx.1)
    e.symm hc hq ?_ hy hr
  intro x hs
  refine ⟨hw x hs,?_⟩
  change R.y (Φ (e.symm x).val) ∈ d.U₁
  rw [(hp _ (interior_subset (hq hs)) (hw x hs)).1,hu]
  change d.target (e.symm x) ∈ cylinder (3*a/4) 5
  rw [hy x hs]
  exact ⟨by simp; positivity,by simpa using
    (mem_closedBall_zero_iff.mp hs).trans_lt (by norm_num : (4:ℝ) < 5)⟩

theorem control_of_cap (cap : Cap f pstar) (ha : 0 < a) (hε : 0 < ε) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (ht : T ≤ delta a ε A B) (hl : ∀ p, Curvature.lapse I g t p ≤ 1)
    (hb : ∀ p, Real.sqrt (g p (acceleration h p) (acceleration h p)) ≤ A)
    (hv : R.V = cylinder a 6) (hi : d.Q₁ = closedCylinder (a/2) 4)
    (hm : ∀ y ∈ R.V, ‖R.G y‖ ≤ 8) (hn : ∀ y ∈ R.V, ‖(R.G y).inverse‖ ≤ 8)
    (hd : ∀ y ∈ R.V, entryLength (fderiv ℝ R.G y) ≤ B)
    (hc : ∀ y ∈ R.V, ‖R.G y - R.G (point 0 (spacePart y))‖ ≤ 1/100)
    (hr : ∀ y ∈ R.V, y 0 = 0 → ∀ w, R.G y (axis 0) w = -w 0)
    (hs : ∀ y ∈ R.V, y 0 = 0 → ∀ w : Target, w 0 = 0 → ‖w‖ ^ 2 / 4 ≤ R.G y w w) :
    Control f a ε A B pstar := by
  refine ⟨ha,hε,hA,hB,ht,hl,hb,hm,hn,hd,?_,hc,hr,hs,?_,?_⟩
  · intro y hy
    rw [hv] at hy ⊢
    exact ⟨by simpa using ha,by simpa using hy.2⟩
  · intro y hy hx
    rw [hi]
    exact ⟨hy,hx⟩
  · intro x hx
    have hh := mem_closedBall_zero_iff.mpr hx.le
    exact ⟨cap.position x hh,cap.normal x hh⟩

end SmallGraph
end Curvature.Registration
