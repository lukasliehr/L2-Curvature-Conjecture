import Curvature.Exterior.GraphFields.Second.Formula
import Curvature.Exterior.GraphJets.Bounds.Composition

/-!
# Uniform jets of the second form

For `st:fd094-1:graph-fields`, compactness controls the coefficient
on the state space. Each differentiated term retains one derivative
of the spacetime metric or at least two of the spatial graph height.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphFields.Second

open Einstein (Mat SpatialVector)
open GraphJets (Q₁ state u Q₁_smooth state_mem state_smooth u_smooth hessian_smooth hessian_operator)
open GraphJets.Coefficients (State Jet)
open GraphJets.Bounds (jet_pair jet_apply)
open Extension.Ball.Density (D₂)
open Interior.Cutoff (Array₂)
open Interior (O)
open Optical.JetProducts (jet jet_le nonneg term composition)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {K : ℝ}

/-- The bound is linear in the jet of the differentiated data. -/
private theorem apply_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : State → E →L[ℝ] Mat 3} (hF : ContDiffOn ℝ ∞ F Normal.U)
    (m : ℕ) (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {P : SpatialVector → State} {R : SpatialVector → E} {z : SpatialVector},
      ContDiffAt ℝ ∞ P z → ContDiffAt ℝ ∞ R z → P z ∈ GraphJets.Coefficients.K →
      jet m P z ≤ K → jet m (fun w => F (P w) (R w)) z ≤ B * jet m R z := by
  obtain ⟨C,hC,h⟩ := Optical.JetProducts.compact Normal.opened
    GraphJets.Coefficients.K_compact Normal.subset hF m
  have := Optical.JetProducts.one_le m
  refine ⟨2^m * (Optical.JetProducts.C m * K^m * C),by positivity,?_⟩
  intro P R z hP hR hz hk
  have hf := hF.contDiffAt (Normal.opened.mem_nhds (Normal.subset hz))
  have hh := composition hf hP hK hk (h _ hz)
  exact (jet_apply (hf.comp z hP) hR m).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) nonneg)

private theorem data_bound {z : SpatialVector} {m : ℕ} {a : ℝ}
    {g : SpatialVector → ℝ} {Q : SpatialVector → Jet}
    (hz : z ∈ O (3/8)) (hg : ContDiffOn ℝ ∞ g (O (3/8))) (hq : ContDiffAt ℝ ∞ Q z)
    (h₁ : jet (m+2) g z ≤ a) (h₂ : jet m Q z ≤ a) :
    jet m (fun w => (D₂ g w,Q w)) z ≤ 3*a := by
  have hD := (hessian_smooth isOpen_ball hg).contDiffAt (isOpen_ball.mem_nhds hz)
  refine (jet_pair hD hq m).trans (max_le (jet_le fun i hi => ?_)
    (h₂.trans (le_mul_of_one_le_left (nonneg.trans h₂) (by norm_num))))
  exact (hessian_operator isOpen_ball hg hz i).trans
    (mul_le_mul_of_nonneg_left ((term (Nat.add_le_add_right hi 2)).trans h₁) (by norm_num))

set_option maxHeartbeats 450000 in
theorem estimate (m : ℕ) (hK : 1 ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ}
      {c z : SpatialVector} {C : ℕ → ℝ} {d : Comparison p η f j c τ M C}
      {Y : ℝ × SpatialVector → SpatialVector},
      Buffered d H Y → t ∈ Icc 0 (width f j) → z ∈ O (3/8) →
      jet m (state d Y t) z ≤ K → jet m (Q₁ d Y t) z ≤ K * f.enlarged η j →
      jet (m+2) (u d Y t) z ≤ K * f.enlarged η j →
      jet m (d.graphSecond Y t) z ≤ D * f.enlarged η j := by
  obtain ⟨B,hB,hb⟩ := apply_bound (E := Data) (F := formula) smooth m hK
  refine ⟨B*(3*K),by positivity,?_⟩
  intro p η τ M H t f j c z C d Y h ht hz hP hQ hu
  let R : SpatialVector → Data := fun w => (D₂ (u d Y t) w,Q₁ d Y t w)
  have he : d.graphSecond Y t =ᶠ[𝓝 z] fun w => formula (state d Y t w) (R w) :=
    (isOpen_ball.eventually_mem hz).mono fun _ hw => actual h ht hw
  have hg := u_smooth h ht
  have hq := (Q₁_smooth d h ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have hr : ContDiffAt ℝ ∞ R z :=
    ((hessian_smooth isOpen_ball hg).contDiffAt (isOpen_ball.mem_nhds hz)).prodMk hq
  have hs := (state_smooth d h ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have h₀ := hb hs hr (state_mem d h ht hz) hP
  rw [Optical.JetProducts.congr he]
  exact h₀.trans ((mul_le_mul_of_nonneg_left (data_bound hz hg hq hu hQ) hB.le).trans_eq
    (by ring))

theorem graph_smooth {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ}
    {c : SpatialVector} {C : ℕ → ℝ} {d : Comparison p η f j c τ M C}
    {Y : ℝ × SpatialVector → SpatialVector}
    (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) :
    ContDiffOn ℝ ∞ (d.graphSecond Y t) (O (3/8)) := by
  have hp := smooth.comp (state_smooth d h ht)
    (fun z hz => Normal.subset (state_mem d h ht hz))
  have hr := (hessian_smooth isOpen_ball (u_smooth h ht)).prodMk (Q₁_smooth d h ht)
  exact (hp.clm_apply hr).congr fun z hz => actual h ht hz

end Curvature.Exterior.GraphFields.Second
