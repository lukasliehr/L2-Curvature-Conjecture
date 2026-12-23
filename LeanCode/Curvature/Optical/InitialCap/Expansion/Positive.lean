import Curvature.Initial.Cap.Outer
import Curvature.Initial.SelectedGraphs
import Curvature.Initial.NormalLapseRecovery.Decay
import Curvature.Optical.InitialCap.Expansion.Common

/-!
# The bounds of one slice at positive size

For Lemma `st:fd096-3:expansion`. The selected graph lemma controls the physical graph data. The
exterior integrals control the first derivatives of the lapse and of the expansion away from the
core, and the normal packet controls the normal derivative of the lapse on every level.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis Gradient classicalGradient)
open Sharp (X)
open DiagonalCaps (H1real)
open CutTrace (Weak)
open SelectedCartesian (dTheta)
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)
open Weighted (unweightedNorm)
open Continuity (Na times)
open Local (rotate)
open Cap.Outer (ρ PairArray)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- A linear contraction of a smooth array in the first Sobolev space. -/
theorem h1_image {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {f : Ambient → E} (hf : ContDiff ℝ ∞ f) {B : ℝ} (hp : 0 ≤ B)
    (hB : unweightedNorm ⊤ 1 f ≤ ENNReal.ofReal B) (L : E →L[ℝ] E') (hL : ∀ v, ‖L v‖ ≤ ‖v‖) :
    H1real (fun x => L (f x)) ≤ ENNReal.ofReal (B + 2*B) := by
  have hd (x : Ambient) : ‖classicalGradient (fun x => L (f x)) x‖ ≤ ‖classicalGradient f x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have he := (L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    change ‖fderiv ℝ (⇑L ∘ f) x (axis i)‖ ≤ ‖fderiv ℝ f x (axis i)‖
    rw [he]
    exact hL _
  rw [ENNReal.ofReal_add hp (by positivity)]
  exact SelectedCartesian.h1 ((L.contDiff.comp hf).of_le (by simp))
    ((eLpNorm_mono fun x => hL (f x)).trans (low_two hB))
    ((eLpNorm_mono hd).trans (low_gradient_two hf hB))

/-- One column of the array of first derivatives. -/
def columnL (b : Bool) : PairArray →L[ℝ] Gradient 3 ℝ := LinearMap.toContinuousLinearMap {
  toFun v := WithLp.toLp 2 fun i => v (b,i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl }

theorem columnL_le (b : Bool) (v : PairArray) : ‖columnL b v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun b => ∑ i, ‖v (b,i)‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)

theorem outer_column {f : Cap.Outer.Pair → Cap.Outer.Output} {w : Sphere}
    (hf : ContDiffOn ℝ ∞ f Cap.Outer.Ω) {B : ℝ} (hp : 0 ≤ B)
    (h : Cap.integer volume 1 (Cap.Outer.cut f w) ≤ ENNReal.ofReal B) (b : Bool) :
    H1real (fun x => (1 - ρ x) • classicalGradient (Cap.Outer.field f w (Cap.Outer.column b)) x) ≤
      ENNReal.ofReal (B + 2*B) := by
  have hs := Cap.Outer.smooth_cut hf w
  rw [Cap.integer_global hs] at h
  exact h1_image hs hp h (columnL b) (columnL_le b)

open scoped Classical in
/-- A rotation frame with a prescribed matrix in one direction. -/
def adaptedFrame (B : StripSelection.Frame) (w : Sphere) (Q : Mat 3) (h₁ : Qᵀ * Q = 1)
    (h₂ : euclideanOperator Q (axis 2) = w.val) : StripSelection.Frame where
  Q z := if z = w then Q else B.Q z
  orthogonal z := by
    split_ifs
    exacts [h₁,B.orthogonal z]
  last z := by
    split_ifs with h
    · rw [h₂,h]
    · exact B.last z

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The normal derivative of the lapse on the part of a level in the core. -/
theorem core_trace (P : Choices p) {C₁ : ℝ} (hC : 0 ≤ C₁) (D : CutoffInput p)
    (hs : D.d.η.toReal ≤ P.threshold) (hη : 0 < D.d.η.toReal)
    (hN : NormalPacket.Statement P.strip D (P.strip.uniform D hs) C₁)
    (C : Slice) (r : Bounds.Regular C.g C.u) (hg : C.g = D.h) (B : StripSelection.Frame)
    (hu : C.u = P.U D hs B) {w : Sphere} {v : ℝ} (S : Section C.u w v) :
    ∃ q : X → ℝ, ContDiff ℝ ∞ q ∧ Weak (1/2) q (C₁ * D.d.η.toReal) ∧
      ∀ y, S.X y ∈ ball (0:Ambient) (3/4) → C.normal w (S.X y) (C.b w) = q y := by
  let B' := adaptedFrame B w S.Q S.orthogonal S.vertical
  have hB : B'.Q w = S.Q := if_pos rfl
  let U := P.strip.uniform D hs
  let F := StripSelection.phase U B'
  have hu' : C.u = CutoffData.U P.spatial F := hu.trans (P.independent D hs B B')
  have m : CoreAgreement.Match D.g F r := by
    have r' : Bounds.Regular D.h (CutoffData.U P.spatial F) := by rw [← hg,← hu']; exact r
    have m' := CoreAgreement.physical D U B' P.spatial r'
    exact ⟨by rw [hg]; exact m'.metric,fun w => by rw [hu']; exact m'.phase w,m'.inside⟩
  let H := P.strip.trial D hs hη U (B'.Q w) (B'.orthogonal w)
  have hl {y : X} (hy : S.X y ∈ ball (0:Ambient) (3/4)) :
      F.labels w (S.X y) = (v,y) ∧ S.X y ∈ F.S w := by
    refine ⟨Prod.ext ((m.phase w hy).symm.trans (S.X_level y)) ?_,(m.inside w hy).1⟩
    change EntireGraph.foot (B'.Q w) (S.X y) = y
    rw [hB]
    exact EntireGraph.foot_right S.orthogonal y (S.f y)
  by_cases hv : v ∈ times 2
  · have hd := NormalLapseRecovery.data_Na H
    have hc := hd.slice_smooth [] hv
    refine ⟨_,hc.neg,(Weak.of_size (by positivity) hc.continuous ?_).neg,fun y hy => ?_⟩
    · have h := (hN (B'.Q w) (B'.orthogonal w)).bound
      have h₁ := (le_iSup₂_of_le (f := fun t (_ : t ∈ PlanarHeat.I 2) =>
        BranchEnergy.level (1/2) (Function.curry (Na (NormalPacket.cap U (B'.Q w)
          (B'.orthogonal w)) (rotate (B'.Q w) D.g) (U.member (B'.Q w)
            (B'.orthogonal w)).graph.solution.f (U.member (B'.Q w)
              (B'.orthogonal w)).graph.solution.dt)) t) v hv le_rfl)
      refine h₁.trans (le_trans ?_ h)
      unfold NormalPacket.total
      exact le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
    · obtain ⟨h₁,h₂⟩ := hl hy
      rw [normal_core C r w m hy D.positive]
      have hX : F.X w (v,y) = S.X y := by rw [← h₁]; exact F.X_labels w h₂
      rw [← hX]
      exact congrArg Neg.neg (LowBounds.q_eq H (fun _ _ => rfl) ⟨hv,trivial⟩)
  · refine ⟨fun _ => 0,contDiff_const,weak_zero (by positivity),fun y hy => ?_⟩
    obtain ⟨h₁,h₂⟩ := hl hy
    have h₃ := F.labels_mem w h₂
    rw [h₁] at h₃
    exact absurd h₃.1 hv

/-- An outer field of the array is bounded by the array. -/
theorem outer_value {f : Cap.Outer.Pair → Cap.Outer.Output} {w : Sphere}
    (hf : ContDiffOn ℝ ∞ f Cap.Outer.Ω) {B : ℝ} (hB : 0 ≤ B)
    (h : Cap.Outer.bulk (CapArea.frame w) f ≤ ENNReal.ofReal B) {x : Ambient}
    (hx : x ∈ Cap.Outer.region) : |Cap.Outer.field f w Cap.Outer.trace x| ≤ B := by
  have h₁ := Cap.Outer.read_le (CapArea.frame w) f
    (r := (Cap.Outer.trace,none)) rfl x
  rw [Cap.Outer.read_space hf (CapArea.frame w) _ _ [] rfl x] at h₁
  have h₂ : ‖Cap.Outer.F (CapArea.frame w) f x‖ₑ ≤ ENNReal.ofReal B := by
    refine le_trans ?_ h
    rw [Cap.Outer.bulk]
    exact (le_iSup₂_of_le (f := fun x (_ : x ∈ Cap.Outer.region) =>
      ‖Cap.Outer.F (CapArea.frame w) f x‖ₑ) x hx le_rfl).trans
        ((le_add_of_nonneg_left bot_le).trans le_self_add)
  rw [← ofReal_norm] at h₂
  exact h₁.trans ((ENNReal.ofReal_le_ofReal_iff hB).mp h₂)

/-- The bounds of one slice at positive size, with constants chosen before the data. -/
theorem common_positive (P : Choices p) : ∃ K ε : ℝ, 1 ≤ K ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (B : StripSelection.Frame)
      {n : Ambient → ℝ} (hn : ContDiff ℝ ∞ n) (hp : ∀ x, 0 < n x),
      0 < D.d.η.toReal → D.d.η.toReal ≤ ε → Common (slice P D hs B hn hp) K D.d.η.toReal := by
  obtain ⟨W,hW,hδ,-,hr⟩ := SelectedGraphs.uniform P.strip P.spatial
  obtain ⟨-,C₀,hC₀,ho⟩ := Cap.Outer.outer_integrals p W.common_one
  obtain ⟨_,_,hc⟩ := Cap.Outer.compare W.common_one (Cap.Outer.geometricCost_pos p).le
  obtain ⟨C₁,hC₁,ε₁,hε₁,hN⟩ := NormalPacket.uniform P.strip
  refine ⟨W.Cb + 3*C₀ + C₁,min W.threshold ε₁,by linarith,lt_min hδ.1 hε₁.1,
    (min_le_left _ _).trans W.unit,fun D hs B n hn hp hη he => ?_⟩
  have h₁ := he.trans (min_le_left _ _)
  have h₂ := he.trans (min_le_right _ _)
  let η := D.d.η.toReal
  have hη' : 0 ≤ η := hη.le
  let U := P.strip.uniform D hs
  obtain ⟨r,R,h⟩ := hr D hη h₁ U B
  have hd := SelectedGraphs.ready W D U B hη h₁
  have hsh := hd.shell
  have hone : η ≤ 1 := h₁.trans W.unit
  have hout := ho D ⟨hη,hone⟩ _ hsh D.h D.l (.inl ⟨rfl,rfl⟩)
  let C := slice P D hs B hn hp
  let q : Bounds.Regular C.g C.u := R.toRegular
  have hf := (hc ⟨hη',hone⟩ hsh (Cap.Outer.Chosen.geometry (D := D) (.inl ⟨rfl,rfl⟩))).smooth
  have hK₁ : W.Cb * η ≤ (W.Cb + 3*C₀ + C₁) * η :=
    mul_le_mul_of_nonneg_right (by linarith) hη'
  have hK₂ : C₀ * η ≤ (W.Cb + 3*C₀ + C₁) * η :=
    mul_le_mul_of_nonneg_right (by linarith) hη'
  have hK₃ : C₀ * η + 2 * (C₀ * η) ≤ (W.Cb + 3*C₀ + C₁) * η := by
    rw [← one_add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hη'
  have hK₄ : C₁ * η ≤ (W.Cb + 3*C₀ + C₁) * η :=
    mul_le_mul_of_nonneg_right (by linarith) hη'
  have hn' := P.strip.normalized D
  have m : CoreAgreement.Match D.g (StripSelection.phase U B) q :=
    CoreAgreement.physical D U B P.spatial q
  have hcore (w : Sphere) (x : Ambient) (hx : x ∈ ball (0:Ambient) (3/4)) :
      C.tau w x = C.b w x - 1 := by
    refine tau_core C q w m (k := D.k) (fun y hy => ?_) hd.strip.equation
      (fun y _ => (hn'.physical y).1) hx
    exact ((hn'.core y (mem_ball_zero_iff.mp hy).le).2).symm
  have herr (w : Sphere) (x : Ambient) : ShellPointwise.errors q w x ≤ W.Cb * η :=
    (h.bounds w).physical x
  refine ⟨q.regular,fun w x => (h.close w x).trans hK₁,fun w x => (herr w x).trans hK₁,
    fun w => ?_,fun w => ?_,fun w v S => ?_,fun w x => ?_,hcore,fun w => ?_,fun w => ?_,
    fun w v S => ?_⟩
  · exact ((le_self_add.trans le_self_add).trans (h.bounds w).trace).trans
      (ENNReal.ofReal_le_ofReal hK₁)
  · exact (((le_add_of_nonneg_left bot_le).trans le_self_add).trans
      (h.bounds w).trace).trans (ENNReal.ofReal_le_ofReal hK₁)
  · have he : C.lapseLength w = ShellPointwise.dPa q w := funext (lapse_eq C q w)
    rw [Section.two,Measure.restrict_univ,show (slice P D hs B hn hp).lapseLength w = _ from he]
    exact ((bridge_trace R S _ 2).trans ((le_add_of_nonneg_left bot_le).trans
      (h.bounds w).trace)).trans (ENNReal.ofReal_le_ofReal hK₁)
  · by_cases hx : x ∈ ball (0:Ambient) (3/4)
    · rw [show (slice P D hs B hn hp).tau w x = _ from hcore w x hx]
      exact ((le_add_of_nonneg_right (norm_nonneg _)).trans
        (errors_split C q w x (herr w x)).1).trans hK₁
    · have hx' : x ∈ Cap.Outer.region := ShellPointwise.mem_region hx
      rw [show (slice P D hs B hn hp).tau w = _ from tau_field C q w hsh]
      exact (outer_value hf (by positivity) (hout.exterior (CapArea.frame w)) hx').trans hK₂
  · rw [show (slice P D hs B hn hp).tau w = _ from tau_field C q w hsh]
    exact (outer_column hf (by positivity) (hout.integer_bound w) false).trans
      (ENNReal.ofReal_le_ofReal hK₃)
  · rw [show (slice P D hs B hn hp).b w = _ from b_field C q w hsh]
    exact (outer_column hf (by positivity) (hout.integer_bound w) true).trans
      (ENNReal.ofReal_le_ofReal hK₃)
  · obtain ⟨φ,h₃,h₄,h₅⟩ := core_trace P (zero_le_one.trans hC₁) D hs hη (hN D h₂ U) C q rfl B rfl S
    exact ⟨φ,h₃,h₄.mono hK₄,h₅⟩

end Curvature.Optical.InitialCap
