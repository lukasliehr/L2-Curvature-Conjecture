import Curvature.Registration.SmallGraph.Matching

/-!
# Small graphs for a terminal patch with a geometric matching

In `st:fe001-1:graphs` the diffeomorphism of the terminal patch is
expressed in the spatial coordinates of the model. The geometric
isometry near its compact core is still an input in this reduction.
The conclusion uses the entire preimage of the open set on each leaf.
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

def Conclusion (h : Physical I g J t F 0 T γ) (V : Set Target) (G : Target → Chart.Form Target)
    (e : OpenPartialHomeomorph (Leaf J t c) X) (ε : ℝ) : Prop :=
  ∃ (Y : M → Target) (W : Set M), IsOpen W ∧ ContMDiff I D₄ ∞ Y ∧
    HasChartExtensions I D₄ Y ∧ InjOn Y W ∧ MapsTo Y W V ∧
    (∀ p ∈ W, (mvfderiv I Y p).IsInvertible ∧
      ∀ v w, g p v w = G (Y p) (mvfderiv I Y p v) (mvfderiv I Y p w)) ∧
    (∀ s : J, ∃ (χ : OpenPartialHomeomorph (Leaf J t s) X) (k : X → ℝ),
      χ ∈ maximalAtlas S ∞ (Leaf J t s) ∧ χ.source = inclusion J t s ⁻¹' W ∧
      χ.target = ball 0 3 ∧ (∀ p : Leaf J t s, χ p = spatial Y p.val) ∧
      ContDiffOn ℝ ∞ k (ball 0 3) ∧ ∀ x ∈ ball (0:X) 3,
        Y (χ.symm x).val = point (k x) x ∧ |k x| ≤ ε ∧ ‖fderiv ℝ k x‖ ≤ ε ∧
        ‖pushedNormal I g t Y (χ.symm x).val - axis 0‖ ≤ 1/100) ∧
    inclusion J t c ⁻¹' W = e.source ∩ e ⁻¹' ball 0 3 ∧
    (∀ q : Leaf J t c, q.val ∈ W → Y q.val = point 0 (e q)) ∧
    ∀ q ∈ e.source, e q ∈ ball 0 1 → ∀ s ∈ Icc 0 T,
      let p := F (s,h.param.label q.val)
      p ∈ W ∧ ‖spatial Y p‖ < 2

theorem Conclusion.congr {V : Set Target} {G G' : Target → Chart.Form Target}
    (hY : Conclusion h V G e ε) (he : EqOn G G' V) : Conclusion h V G' e ε := by
  obtain ⟨Y,W,hw,hy,hx,hi,hm,ht,hs⟩ := hY
  refine ⟨Y,W,hw,hy,hx,hi,hm,fun p hp => ⟨(ht p hp).1,fun v w => ?_⟩,hs⟩
  rw [← he (hm hp)]
  exact (ht p hp).2 v w

theorem conclusion_of_cap (ctrl : Control f a ε A B (fun x => (e.symm x).val))
    (cap : Cap f (fun x => (e.symm x).val)) (hv : R.V = cylinder a 6)
    (he : e.target = ball 0 5) : Conclusion h R.V R.G e ε := by
  obtain ⟨W,φ,κ,hw,hi,_,hs,_,ht,hz,hc⟩ := graphs ctrl cap hv
  have hh (q : Leaf J t c) (hq : q.val ∈ W) :
      ∃ x ∈ ball (0:X) 3, e.symm x = q ∧ e q = x := by
    obtain ⟨x,hx,hx'⟩ := ht.le (show q.val ∈ W ∩ t ⁻¹' {T} from
      ⟨hq,q.property.trans d.top⟩)
    have hq' : e.symm x = q := Subtype.ext hx'
    have hm : x ∈ e.target := by rw [he]; exact ball_subset_ball (by norm_num) hx
    exact ⟨x,hx,hq',hq' ▸ e.right_inv hm⟩
  refine ⟨f.Y,W,hw.openSet,f.solution.smooth,f.solution.extensions,hi,
    fun _ hp => d.subV (hw.atPoint _ hp).mem,fun p hp =>
      ⟨(hw.atPoint p hp).invertible,(hw.atPoint p hp).metric⟩,?_,?_,?_,?_⟩
  · intro s
    obtain ⟨χ,hχ,hu,ht',he',hx,hk,hl⟩ := hs s
    refine ⟨χ,fun x => κ (s.val,x),hχ,hu,ht',he',hk,fun x hm => ?_⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hl x hm
    rw [hx x hm]
    exact ⟨h₁,h₂.le,h₃.le,h₄⟩
  · ext q
    constructor
    · intro hq
      obtain ⟨x,hx,rfl,he'⟩ := hh q hq
      have hm : x ∈ e.target := by rw [he]; exact ball_subset_ball (by norm_num) hx
      exact ⟨e.map_target hm,show e (e.symm x) ∈ ball 0 3 by rw [he']; exact hx⟩
    · rintro ⟨hq,hx⟩
      exact (ht.ge (show q.val ∈ (fun x => (e.symm x).val) '' ball (0:X) 3 from
        ⟨e q,hx,congrArg Subtype.val (e.left_inv hq)⟩)).1
  · intro q hq
    obtain ⟨x,hx,rfl,he'⟩ := hh q hq
    rw [he']
    exact hz x hx
  · intro q hq hx
    have hu := hc (e q) hx
    rw [e.left_inv hq] at hu
    exact hu

theorem graphs_of_matching (hs : h.Smooth) (hz : h.Vacuum) (htop : c.val = T)
    (ha : 0 < a) (hε : 0 < ε) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (ht : T ≤ delta a ε A B) (hl : ∀ p, Curvature.lapse I g t p ≤ 1)
    (hb : ∀ p, Real.sqrt (g p (acceleration h p) (acceleration h p)) ≤ A)
    (hv : R.V = cylinder a 6)
    (hm : ∀ y ∈ R.V, ‖R.G y‖ ≤ 8) (hn : ∀ y ∈ R.V, ‖(R.G y).inverse‖ ≤ 8)
    (hd : ∀ y ∈ R.V, entryLength (fderiv ℝ R.G y) ≤ B)
    (hc : ∀ y ∈ R.V, ‖R.G y - R.G (point 0 (spacePart y))‖ ≤ 1/100)
    (hr : ∀ y ∈ R.V, y 0 = 0 → ∀ w, R.G y (axis 0) w = -w 0)
    (hg : ∀ y ∈ R.V, y 0 = 0 → ∀ w : Target, w 0 = 0 → ‖w‖ ^ 2 / 4 ≤ R.G y w w)
    (hat : e ∈ maximalAtlas S ∞ (Leaf J t c)) (he : e.target = ball 0 5)
    (h₁ : ∀ q ∈ e.source, inducedField S D₄ (R.zeroLevel ∘ e) R.g q =
      inducedField S I (inclusion J t c) g q)
    (h₂ : ∀ q ∈ e.source, inducedField S D₄ (R.zeroLevel ∘ e) R.k q = h.second c q)
    {W : Set M} {Φ : M → P}
    (hi : IsometryOn I D₄ g R.g W Φ) (hy : MapsTo Φ W R.y.source)
    (hf : ∀ p ∈ W, ∀ v, h.orientation.future p v → R.o.future (Φ p) (mfderiv I D₄ Φ p v))
    (hw : ∀ x ∈ closedBall (0:X) 4, (e.symm x).val ∈ W)
    (hx : ∀ q ∈ e.source, q.val ∈ W → Φ q.val = R.zeroLevel (e q) ∧
      mfderiv I D₄ Φ q.val (normal I g t q.val) = R.T (Φ q.val)) :
    Conclusion h R.V R.G e ε := by
  obtain ⟨d,⟨f⟩,hq,hu,_,_,hk,hψ⟩ := registration hs hz htop ha hv hat he h₁ h₂
  have cap := matched_cap f ha hv he hu hk hψ hr hi hy hf hw hx
  exact conclusion_of_cap (control_of_cap cap ha hε hA hB ht hl hb hv hq hm hn hd hc hr hg) cap hv he

end SmallGraph
end Curvature.Registration
