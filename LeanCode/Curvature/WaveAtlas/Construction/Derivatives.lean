import Curvature.WaveAtlas.Construction.Plan
import Curvature.WaveAtlas.Construction.Family
import Curvature.WaveAtlas.Images
import Curvature.WaveAtlas.JetBounds

/-!
# Displacements and derivative bounds on the extended domains

Step 4 of Theorem 132.29. The separate spatial and temporal
estimates also give the full differential bounds in the product
norm, hence on Euclidean unit vectors.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Construction

open Harmonic (X)
open Einstein (point spacetime spacePart)
local notation "S₃" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S₃ ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M H t : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {c : Constants L Λ M}

private theorem joint {F : ℝ × X → X} {x : X} {b d : ℝ}
    (hf : DifferentiableAt ℝ F (t,x)) (h : ‖deriv (fun s => F (s,x)) t‖ ≤ b)
    (k : ‖fderiv ℝ (fun y => F (t,y)) x‖ ≤ d) :
    ‖fderiv ℝ F (t,x)‖ ≤ b + d := by
  let D := fderiv ℝ F (t,x)
  have he : deriv (fun s => F (s,x)) t = D (1,0) :=
    (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ x))).deriv
  have hd (v : X) : fderiv ℝ (fun y => F (t,y)) x v = D (0,v) :=
    DFunLike.congr_fun (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv v
  have hb := (norm_nonneg _).trans h
  have hD := (norm_nonneg _).trans k
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hb hD) fun w => ?_
  have hw : w = w.1 • ((1:ℝ),(0:X)) + (0,w.2) := by ext <;> simp
  change ‖D w‖ ≤ _
  conv_lhs => rw [hw,map_add,map_smul]
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,mul_comm,← he]
    exact mul_le_mul h (norm_fst_le w) (norm_nonneg _) hb
  · rw [← hd]
    exact ((fderiv ℝ (fun y => F (t,y)) x).le_of_opNorm_le k _).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le w) hD)

namespace Family
variable (W : Family c P) (D : Assignments L E) (α : A) (k : D.Label)

omit [IsManifold S₃ ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
  [NoncompactSpace Y] in
theorem extended_time (c : Constants L Λ M) (ht : t ∈ Ioo (-(2*c.a)) (2*c.a)) :
    t ∈ Ioo (-c.T) c.T := Ioo_subset_Ioo (neg_le_neg c.twice_lt.le) c.twice_lt.le ht

theorem maps (ht : t ∈ Ioo (-(2*c.a)) (2*c.a)) (x : X) :
    ‖D.Ymap W.Q α k (t,x) - x‖ ≤ c.C * |t| ∧
    ‖D.Xmap W.Q α k (t,x) - x‖ ≤ c.C * |t| ∧
    ‖fderiv ℝ (D.Ymap W.Q α k) (t,x)‖ ≤ c.C ∧
    ‖fderiv ℝ (D.Xmap W.Q α k) (t,x)‖ ≤ c.C := by
  have hs := extended_time c ht
  obtain ⟨hy,hx,hty,htx,hsy,hsx⟩ := D.bounds W.Q α k hs x
  have hq : (t,x) ∈ Einstein.NormalFlow.box c.T univ := ⟨hs,trivial⟩
  have ho : IsOpen (Einstein.NormalFlow.box c.T univ) := isOpen_Ioo.prod isOpen_univ
  have h₁ := ((D.Ymap_smooth W.Q α k).contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)
  have h₂ := ((D.Xmap_smooth W.Q α k).contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)
  have hm := mul_le_mul_of_nonneg_right c.C_maps.1 (abs_nonneg t)
  have he : (1 + Flow.c Λ) * (1 + Flow.E Λ c.T c.J) ≤ c.C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hc := Constants.speed_pos c.lower
  have hE : 0 < Flow.E Λ c.T c.J := Real.exp_pos _
  refine ⟨hy.trans hm,hx.trans hm,(joint h₁ hty hsy).trans ?_,(joint h₂ htx hsx).trans ?_⟩
  · linarith [mul_pos hc hE]
  · linarith

theorem high (α : A) (k : D.Label) {p : ℕ} (hp : 1 ≤ p) (ht : t ∈ Ioo (-c.a) c.a)
    (x : X) : ‖JetBounds.entries p (D.G W.Q α k) (point t x)‖ ≤ c.jet B p := by
  have hs := c.in_wave (t := t) (Ioo_subset_Ioo
    (by linarith [c.a_pos,c.twice_lt]) (by linarith [c.a_pos,c.twice_lt]) ht)
  exact D.jet_bound W.Q α k (W.packet α (D.patch k)) hp hs x

end Family
end Curvature.WaveAtlas.Construction
