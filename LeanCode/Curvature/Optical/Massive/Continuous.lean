import Curvature.Optical.Massive.Continuous.Operators
import Curvature.Optical.Massive.Graph

/-!
# Strong continuity of the inverse and the differentiated inverse

Lemma `st:fm110-2:continuous-inverse`. The bound and threshold are
uniform in the choice of block, sign, order, and interval. The
fixed-vector continuity statements give both measurability assertions
by `Strong.stronglyMeasurable` and `Strong.aestronglyMeasurable`,
with independence of representatives by `Strong.congr`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Massive.ContinuousInverse

open Heat.Parameter (Time)
open Sharp (X Cutoff)
open Sobolev (L2Class Hs Gradient axis)
open Graph (Shifted Derivative Models read write zero)

variable {I W : Type*} [TopologicalSpace I]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η C a b c : ℝ} {D : Block W} {P : I → Small C₀ h η} {d : ℂ}

set_option maxHeartbeats 550000

/-- At the pivot the component equation describes the entire closed graph. -/
theorem graph_iff {Q : Small C₀ h η} (M : Models D Q C) (hd : D.Clifford)
    (S : Shifted D Q 0 1 d) (z w : Area Q.toPlane W) :
    (z,w) ∈ (D.core Q.toPlane).closure.graph ↔
      ∃ u : Hs 1 2 W, Hs.physical zero_le_one u = read Q z ∧
        S.e u = zero Q (w + d • z) := by
  have he (u : Hs 1 2 W) : S.e u = zero Q (S.area u) :=
    ((zero Q).apply_symm_apply _).symm
  constructor
  · intro hw
    let u := M.plus.area.symm (w + Complex.I • z)
    have hu : write Q zero_le_one u = z := M.closure_value hd hw
    refine ⟨u,(Graph.write_read Q zero_le_one u).symm.trans (congrArg (read Q) hu),?_⟩
    have hg := S.graph hd u
    rw [hu] at hg
    obtain ⟨v,hv,hv'⟩ := (D.core Q.toPlane).closure.mem_graph_iff.mp hg
    obtain ⟨r,hr,hr'⟩ := (D.core Q.toPlane).closure.mem_graph_iff.mp hw
    have hvw : v = r := Subtype.ext (hv.trans hr.symm)
    have hie : S.area u - d • z = w :=
      (hv'.symm.trans (congrArg (D.core Q.toPlane).closure hvw)).trans hr'
    rw [he,sub_eq_iff_eq_add.mp hie]
  · rintro ⟨u,hu,hw⟩
    have hz : write Q zero_le_one u = z :=
      (read Q).injective ((Graph.write_read Q zero_le_one u).trans hu)
    have ha := (zero Q).injective ((he u).symm.trans hw)
    have hg := S.graph hd u
    rw [hz,ha,add_sub_cancel_right] at hg
    exact hg

structure Bounds (G : ∀ t, Derivative D (P t) a b C)
    (S : ∀ t, Shifted D (P t) a b d) (B : ℝ) : Prop where
  shift : Strong (fun t => (S t).e.toContinuousLinearMap) B
  inverse : Strong (fun t => (S t).e.symm.toContinuousLinearMap) B
  gradient : Strong (fun t => (G t).out) B
  differentiated : Strong (fun t => (G t).out.comp (S t).e.symm.toContinuousLinearMap) B

theorem bounds (H : Coefficients P) (ha : a ≤ 0) (hb : 0 ≤ b) (hC : 1 ≤ C)
    (G : ∀ t, Derivative D (P t) a b C) (S : ∀ t, Shifted D (P t) a b d) :
    Bounds G S (4*C) :=
  ⟨(shift H ha hb S).mono (by linarith),(inverse H ha hb S).mono (by linarith),
    (gradient H ha hb (by linarith) G).mono (by linarith),
    differentiated H ha hb (by linarith) G S⟩

structure Conclusion (M : ∀ t, Models D (P t) C) : Prop where
  plus : Bounds (fun t => (M t).gradient) (fun t => (M t).plus) (4*C)
  minus : Bounds (fun t => (M t).gradient) (fun t => (M t).minus) (4*C)
  halfPlus : Bounds (fun t => (M t).halfGradient) (fun t => (M t).halfPlus) (4*C)
  halfMinus : Bounds (fun t => (M t).halfGradient) (fun t => (M t).halfMinus) (4*C)
  pivot : Strong (fun t => (M t).R₀) (4*C)
  graph : ∀ t, ∀ {l : ℂ} (S : Shifted D (P t) 0 1 l) (z w : Area (P t).toPlane W),
    (z,w) ∈ (D.core (P t).toPlane).closure.graph ↔
      ∃ u : Hs 1 2 W, Hs.physical zero_le_one u = read (P t) z ∧
        S.e u = zero (P t) (w + l • z)

theorem conclusion (hd : D.Clifford) (hC : 1 ≤ C) (H : Coefficients P)
    (M : ∀ t, Models D (P t) C) : Conclusion M :=
  ⟨bounds H le_rfl zero_le_one hC _ _,bounds H le_rfl zero_le_one hC _ _,
    bounds H (by norm_num) (by norm_num) hC _ _,
    bounds H (by norm_num) (by norm_num) hC _ _,R₀ H (by linarith) M,
    fun t _ S => graph_iff (M t) hd S⟩

/-- The parameter set may be a singleton. `Coefficients.of_smooth`
supplies the input on every closed interval in the lemma. -/
def OnFamilies (C₀ c C : ℝ) (D : Block W) : Prop :=
  ∀ {h η T : ℝ} (P : Time T → Small C₀ h η), h + η ≤ c → Coefficients P →
    ∃ M : ∀ t, Models D (P t) C, Conclusion M

theorem onFamilies (hd : D.Clifford) (hC : 1 ≤ C) (H : Graph.Uniform C₀ c C D) :
    OnFamilies C₀ c C D := by
  intro h η T P hs hP
  exact ⟨fun t => (H (P t) hs).some,conclusion hd hC hP _⟩

theorem common (cut : Cutoff) (hC₀ : 1 ≤ C₀) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ (2*C₀)⁻¹ ∧ 1 ≤ C ∧
      OnFamilies C₀ c C block₁ ∧ OnFamilies C₀ c C block₂ ∧
      OnFamilies C₀ c C block₁.extra ∧ OnFamilies C₀ c C block₂.extra := by
  obtain ⟨c,C,hc,hle,hC,h₁,h₂,h₃,h₄⟩ := Graph.common cut hC₀
  exact ⟨c,C,hc,hle,hC,onFamilies clifford₁ hC h₁,onFamilies clifford₂ hC h₂,
    onFamilies clifford₁.extra hC h₃,onFamilies clifford₂.extra hC h₄⟩

end Curvature.Optical.Massive.ContinuousInverse
