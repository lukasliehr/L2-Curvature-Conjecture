import Curvature.Initial.Cap.Outer.Calculus

/-!
# Comparing finite lists of spatial and angular derivatives

For `st:fd096-3:outer-integrals`, lift a smooth finite-dimensional map
to values, two first derivatives, and their mixed derivative.
The lifted map is smooth on the product of the original domain
and the three free slots. Its first derivative on a bounded set
controls the full comparison.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Sobolev (directional)
open CapArea (Frame)
open Angular (Sphere)

abbrev Sample (E : Type*) := E × E × E × E

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Sphere}

def test (b : Frame w) (l : List Dir) (f : Pair → E) := directional (l.map (direction b)) f

def sample (z u v : Pair) (f : Pair → E) : Sample E :=
  (f z,directional [u] f z,directional [v] f z,directional [u,v] f z)

def action (A : E → F) (z : Sample E) : Sample F :=
  (A z.1,fderiv ℝ A z.1 z.2.1,fderiv ℝ A z.1 z.2.2.1,
    fderiv ℝ (fderiv ℝ A) z.1 z.2.1 z.2.2.1 + fderiv ℝ A z.1 z.2.2.2)

variable {A : E → F} {U K : Set E} {f g : Pair → E} {z : Pair}

theorem action_smooth (ho : IsOpen U) (ha : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (action A) {z | z.1 ∈ U} := by
  let V := {z : Sample E | z.1 ∈ U}
  have T {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {Q : E → G}
      (h : ContDiffOn ℝ ∞ Q U) : ContDiffOn ℝ ∞ (fun z : Sample E => Q z.1) V :=
    h.comp contDiffOn_fst fun _ hz => hz
  have hd := ha.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  have he := hd.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  exact (T ha).prodMk (((T hd).clm_apply contDiffOn_snd.fst).prodMk
    (((T hd).clm_apply contDiffOn_snd.snd.fst).prodMk
      ((((T he).clm_apply contDiffOn_snd.fst).clm_apply contDiffOn_snd.snd.fst).add
       ((T hd).clm_apply contDiffOn_snd.snd.snd))))

theorem second (hf : ContDiffAt ℝ ∞ f z) (u v : Pair) :
    directional [u,v] f z = fderiv ℝ (fderiv ℝ f) z u v :=
  DFunLike.congr_fun (Chart.hasFDerivAt_eval
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt v).fderiv u

theorem action_eq (hf : ContDiffAt ℝ ∞ f z) (ha : ContDiffAt ℝ ∞ A (f z)) (u v : Pair) :
    sample z u v (A ∘ f) = action A (sample z u v f) := by
  have H := AngularChain.corrected
    (ha.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) u v 0
  rw [map_zero,map_zero,sub_zero,sub_zero,← second hf,← second (ha.comp z hf)] at H
  have hh (u : Pair) : directional [u] (A ∘ f) z = fderiv ℝ A (f z) (directional [u] f z) :=
    DFunLike.congr_fun (fderiv_comp z (ha.differentiableAt (by simp))
      (hf.differentiableAt (by simp))) u
  rw [sample,hh,hh,H]
  rfl

theorem action_Lip [FiniteDimensional ℝ E]
    (ho : IsOpen U) (ha : ContDiffOn ℝ ∞ A U) (hk : IsClosed K) (hs : K ⊆ U) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : Sample E, ‖x‖ ≤ B → ‖y‖ ≤ B → segment ℝ x.1 y.1 ⊆ K →
      ‖action A x - action A y‖ ≤ C * ‖x-y‖ := by
  let O := {z : Sample E | z.1 ∈ U}
  let T := closedBall (0 : Sample E) B ∩ {z | z.1 ∈ K}
  have hO : IsOpen O := ho.preimage continuous_fst
  have hT : IsCompact T := (isCompact_closedBall _ _).inter_right (hk.preimage continuous_fst)
  have hsub : T ⊆ O := fun _ hz => hs hz.2
  have hc := action_smooth ho ha
  have hd := hc.continuousOn_fderiv_of_isOpen hO (by simp)
  obtain ⟨C,hC⟩ := hT.exists_bound_of_continuousOn (hd.mono hsub)
  refine ⟨max 1 C,le_max_left _ _,fun x y hx hy he => ?_⟩
  have ht : segment ℝ y x ⊆ T := by
    have hh := (convex_closedBall (0 : Sample E) B).segment_subset
      (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
    intro z hz
    refine ⟨hh hz,he ?_⟩
    rw [segment_symm]
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
    exact ⟨a,b,ha,hb,hab,rfl⟩
  exact (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (hc.contDiffAt (hO.mem_nhds (hsub (ht hz)))).differentiableAt (by simp))
    (fun z hz => (hC z (ht hz)).trans (le_max_right _ _))
    (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)

theorem sample_bound (b : Frame w) {B : ℝ} (h : ∀ l : List Dir, l.length ≤ 2 →
    ‖test b l f z‖ ≤ B) (i j : Dir) :
    ‖sample z (direction b i) (direction b j) f‖ ≤ B := by
  simp only [sample,Prod.norm_def,max_le_iff]
  exact ⟨h [] (by decide),h [i] (by simp),h [j] (by simp),h [i,j] (by simp)⟩

theorem sample_close (b : Frame w) {B : ℝ} (h : ∀ l : List Dir, l.length ≤ 2 →
    ‖test b l f z - test b l g z‖ ≤ B) (i j : Dir) :
    ‖sample z (direction b i) (direction b j) f - sample z (direction b i) (direction b j) g‖ ≤ B := by
  simp only [sample,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff]
  exact ⟨h [] (by decide),h [i] (by simp),h [j] (by simp),h [i,j] (by simp)⟩

theorem sample_entries (b : Frame w) {B : ℝ} (h : ∀ i j : Dir,
    ‖sample z (direction b i) (direction b j) f - sample z (direction b i) (direction b j) g‖ ≤ B)
    (l : List Dir) (hl : l.length ≤ 2) : ‖test b l f z - test b l g z‖ ≤ B := by
  simp only [sample,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at h
  rcases l with _|⟨i,_|⟨j,_|⟨k,l⟩⟩⟩
  · exact (h (.inl 0) (.inl 0)).1
  · exact (h i i).2.1
  · exact (h i j).2.2.2
  · simp at hl

theorem comparison [FiniteDimensional ℝ E] (ho : IsOpen U) (ha : ContDiffOn ℝ ∞ A U)
    (hk : IsClosed K) (hs : K ⊆ U) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {w : Sphere} (b : Frame w) {f g : Pair → E} {z : Pair} {r : ℝ},
      ContDiffAt ℝ ∞ f z → ContDiffAt ℝ ∞ g z → segment ℝ (f z) (g z) ⊆ K →
      (∀ l : List Dir, l.length ≤ 2 → ‖test b l f z‖ ≤ B) →
      (∀ l : List Dir, l.length ≤ 2 → ‖test b l g z‖ ≤ B) →
      (∀ l : List Dir, l.length ≤ 2 → ‖test b l f z - test b l g z‖ ≤ r) →
      ∀ l : List Dir, l.length ≤ 2 → ‖test b l (A ∘ f) z - test b l (A ∘ g) z‖ ≤ C*r := by
  obtain ⟨C,hC,h⟩ := action_Lip ho ha hk hs B
  refine ⟨C,hC,?_⟩
  intro w b f g z r hf hg ht h₁ h₂ h₃
  apply sample_entries b
  intro i j
  rw [action_eq hf (ha.contDiffAt (ho.mem_nhds (hs (ht (left_mem_segment ℝ _ _))))),
    action_eq hg (ha.contDiffAt (ho.mem_nhds (hs (ht (right_mem_segment ℝ _ _)))))]
  exact (h _ _ (sample_bound b h₁ i j) (sample_bound b h₂ i j) ht).trans
    (mul_le_mul_of_nonneg_left (sample_close b h₃ i j) (zero_le_one.trans hC))

end Curvature.Initial.Cap.Outer
