import Curvature.Optical.PhaseSlab.Incoming

/-!
# Smooth orthonormal screen frames up to the caps

For `st:error-main:setting`. Near every point of the slab, the caps included, the screens at one
angle have a smooth orthonormal frame. The projection of two constant fields in a chart is
orthonormalized near a point where they are orthonormal.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)

section Planar

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V} {z₀ : V}
    {g : V → Form V} {X Y : V → V}

/-- Two smooth fields which are orthonormal at a point can be orthonormalized near it. The new
fields are combinations of the old ones. -/
theorem orthonormalize (hs : ∀ z ∈ K, ∀ v w, g z v w = g z w v) (hg : ContDiffOn ℝ ∞ g K)
    (hX : ContDiffOn ℝ ∞ X K) (hY : ContDiffOn ℝ ∞ Y K) (hz : z₀ ∈ K)
    (h₁ : g z₀ (X z₀) (X z₀) = 1) (h₂ : g z₀ (Y z₀) (Y z₀) = 1) (h₃ : g z₀ (X z₀) (Y z₀) = 0) :
    ∃ (W : Set V) (α β γ : V → ℝ), IsOpen W ∧ z₀ ∈ W ∧ ContDiffOn ℝ ∞ α (K ∩ W) ∧
      ContDiffOn ℝ ∞ β (K ∩ W) ∧ ContDiffOn ℝ ∞ γ (K ∩ W) ∧ α z₀ = 1 ∧ β z₀ = 0 ∧ γ z₀ = 1 ∧
      ∀ z ∈ K ∩ W, let e := α z • X z; let f := β z • X z + γ z • Y z
        g z e e = 1 ∧ g z f f = 1 ∧ g z e f = 0 := by
  let a : V → ℝ := fun z => g z (X z) (X z)
  let b : V → ℝ := fun z => g z (X z) (Y z)
  let c : V → ℝ := fun z => g z (Y z) (Y z)
  let d : V → ℝ := fun z => a z * c z - b z ^ 2
  have ha : ContDiffOn ℝ ∞ a K := (hg.clm_apply hX).clm_apply hX
  have hb : ContDiffOn ℝ ∞ b K := (hg.clm_apply hX).clm_apply hY
  have hc : ContDiffOn ℝ ∞ c K := (hg.clm_apply hY).clm_apply hY
  have hd : ContDiffOn ℝ ∞ d K := (ha.mul hc).sub (hb.pow 2)
  have hd₀ : d z₀ = 1 := by
    change g z₀ (X z₀) (X z₀) * g z₀ (Y z₀) (Y z₀) - g z₀ (X z₀) (Y z₀) ^ 2 = 1
    rw [h₁,h₂,h₃]
    norm_num
  have ha₀ : a z₀ = 1 := h₁
  have he : ∀ᶠ z in 𝓝[K] z₀, 0 < a z ∧ 0 < d z :=
    ((ha.continuousOn z₀ hz).eventually (lt_mem_nhds (by rw [ha₀]; exact one_pos))).and
      ((hd.continuousOn z₀ hz).eventually (lt_mem_nhds (by rw [hd₀]; exact one_pos)))
  obtain ⟨W,hW,hzW,hh⟩ := mem_nhdsWithin.mp he
  have hp (z : V) (h : z ∈ K ∩ W) : 0 < a z ∧ 0 < d z := hh ⟨h.2,h.1⟩
  have hra : ContDiffOn ℝ ∞ (fun z => (√(a z))⁻¹) (K ∩ W) :=
    ((ha.mono inter_subset_left).sqrt fun z h => (hp z h).1.ne').inv
      fun z h => (Real.sqrt_pos.mpr (hp z h).1).ne'
  have hrd : ContDiffOn ℝ ∞ (fun z => (√(d z))⁻¹) (K ∩ W) :=
    ((hd.mono inter_subset_left).sqrt fun z h => (hp z h).2.ne').inv
      fun z h => (Real.sqrt_pos.mpr (hp z h).2).ne'
  refine ⟨W,fun z => (√(a z))⁻¹,fun z => -(b z * (√(a z))⁻¹ * (√(d z))⁻¹),
    fun z => a z * (√(a z))⁻¹ * (√(d z))⁻¹,hW,hzW,hra,
    (((hb.mono inter_subset_left).mul hra).mul hrd).neg,
    ((ha.mono inter_subset_left).mul hra).mul hrd,?_,?_,?_,fun z h => ?_⟩
  · change (√(a z₀))⁻¹ = 1
    rw [ha₀,Real.sqrt_one,inv_one]
  · change -(b z₀ * _ * _) = 0
    rw [show b z₀ = 0 from h₃,zero_mul,zero_mul,neg_zero]
  · change a z₀ * (√(a z₀))⁻¹ * (√(d z₀))⁻¹ = 1
    rw [ha₀,hd₀,Real.sqrt_one,inv_one,one_mul,one_mul]
  · obtain ⟨h0,h1⟩ := hp z h
    have hsa : (√(a z))⁻¹ ^ 2 * a z = 1 := by
      rw [inv_pow,Real.sq_sqrt h0.le,inv_mul_cancel₀ h0.ne']
    have hsd : (√(d z))⁻¹ ^ 2 * (a z * c z - b z ^ 2) = 1 := by
      rw [inv_pow,Real.sq_sqrt h1.le]
      exact inv_mul_cancel₀ h1.ne'
    set r := (√(a z))⁻¹
    set s := (√(d z))⁻¹
    have hyx : g z (Y z) (X z) = b z := hs z h.1 _ _
    have hxx : g z (X z) (X z) = a z := rfl
    have hxy : g z (X z) (Y z) = b z := rfl
    have hyy : g z (Y z) (Y z) = c z := rfl
    refine ⟨?_,?_,?_⟩ <;>
      simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hxx,hxy,hyx,hyy]
    · linear_combination hsa
    · linear_combination hsd + (s ^ 2 * (a z * c z - b z ^ 2)) * hsa
    · ring

end Planar

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)
    {p : ℝ × M} {θ : A}

/-- Every orthonormal frame of the screen at a point of the slab extends to a smooth orthonormal
frame of the screens near this point, also at the caps. -/
theorem exists_smooth_frame (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {e₀ : Fin 2 → ℝ × E}
    (he₀ : ScreenFrame P p θ e₀) :
    ∃ (e : Fin 2 → ℝ × M → ℝ × E) (W : Set (ℝ × E)), IsOpen W ∧ coords (preferred p) p ∈ W ∧
      (∀ B, e B p = e₀ B) ∧
      (∀ B, ContDiffOn ℝ ∞ (rep (preferred p) (e B)) (region J (preferred (E := E) p) ∩ W)) ∧
      ∀ q : ℝ × M, q.1 ∈ J.carrier → q.2 ∈ (preferred (E := E) p).source →
        coords (preferred p) q ∈ W → ScreenFrame P q θ fun B => e B q := by
  let χ := preferred (E := E) p
  let ψ := chartAt G θ
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := preferred_atlas p
  have hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have hθψ : θ ∈ ψ.source ∩ O := PositivePhase.preferred_angle hθ
  have hx : p.2 ∈ χ.source := preferred_source p
  let Q := P.optics hχ hψ
  let π : ℝ × E → Lin (ℝ × E) (ℝ × E) := fun z => Q.proj (z,ψ θ)
  let g : ℝ × E → Form (ℝ × E) := D.metricIn χ
  let X : Fin 2 → ℝ × E → ℝ × E := fun B z => π z (frame χ p (e₀ B))
  have hπ : ContDiffOn ℝ ∞ π (region J χ) :=
    P.at_angle hχ hψ hθψ (LocalOptics.smooth_proj (P := Q))
  have hg : ContDiffOn ℝ ∞ g (region J χ) :=
    P.at_angle hχ hψ hθψ (LocalMetric.smooth_metric (P := Q.toLocalMetric))
  have hX (B) : ContDiffOn ℝ ∞ (X B) (region J χ) := hπ.clm_apply contDiffOn_const
  have hr {q : ℝ × M} (hq : q.1 ∈ J.carrier) (hy : q.2 ∈ χ.source) :=
    P.jet_chart hχ hψ hq hy hθψ
  have hproj {q : ℝ × M} (hq : q.1 ∈ J.carrier) (hy : q.2 ∈ χ.source) (Y : ℝ × E) :
      frame χ q (P.proj q θ Y) = π (coords χ q) (frame χ q Y) := (hr hq hy).proj Y
  have hX₀ (B) : X B (coords χ p) = frame χ p (e₀ B) := by
    have h := hproj hp hx (e₀ B)
    rw [proj_of_mem P (he₀.mem B)] at h
    exact h.symm
  have hz : coords χ p ∈ region J χ := mem_region.mpr ⟨hp,χ.map_source hx⟩
  have hm (B C) : g (coords χ p) (X B (coords χ p)) (X C (coords χ p)) =
      if B = C then 1 else 0 := by
    rw [hX₀,hX₀]
    exact (D.metricIn_frame hχ hx _ _).trans (he₀.ortho B C)
  obtain ⟨W,α,β,γ,hW,hpW,hα,hβ,hγ,hα₀,hβ₀,hγ₀,ho⟩ := orthonormalize (g := g)
    (fun z hz v w => (P.optics hχ hψ).symm z (mem_patchK.mpr ⟨hz.1.1,hz.2.2⟩) v w) hg (hX 0) (hX 1)
      hz (hm 0 0) (hm 1 1) (hm 0 1)
  let f : Fin 2 → ℝ × E → ℝ × E := ![fun z => α z • X 0 z,fun z => β z • X 0 z + γ z • X 1 z]
  let e : Fin 2 → ℝ × M → ℝ × E := fun B q => (frame χ q).inverse (f B (coords χ q))
  have hf (B) : ContDiffOn ℝ ∞ (f B) (region J χ ∩ W) := by
    refine Fin.cases ?_ (fun i => ?_) B
    · exact hα.smul ((hX 0).mono inter_subset_left)
    · rw [Subsingleton.elim i 0]
      exact (hβ.smul ((hX 0).mono inter_subset_left)).add (hγ.smul ((hX 1).mono inter_subset_left))
  have hfe {q : ℝ × M} (hy : q.2 ∈ χ.source) (B) : frame χ q (e B q) = f B (coords χ q) :=
    frame_inverse hχ hy _
  have hff {q : ℝ × M} (hq : q.1 ∈ J.carrier) (hy : q.2 ∈ χ.source) (hqW : coords χ q ∈ W) (B C) :
      g (coords χ q) (f B (coords χ q)) (f C (coords χ q)) = if B = C then 1 else 0 := by
    have hzq : coords χ q ∈ region J χ := mem_region.mpr ⟨hq,χ.map_source hy⟩
    obtain ⟨h1,h2,h3⟩ := ho _ ⟨hzq,hqW⟩
    have hs := (P.optics hχ hψ).symm (coords χ q) (mem_patchK.mpr ⟨hzq.1.1,hzq.2.2⟩)
    fin_cases B <;> fin_cases C
    · exact h1
    · exact h3
    · exact (hs _ _).trans h3
    · exact h2
  refine ⟨e,W,hW,hpW,fun B => ?_,fun B => (hf B).congr fun z hz => ?_,fun q hq hy hqW => ⟨?_,?_⟩⟩
  · refine (frame_injective hχ hx).injective ((hfe hx B).trans ?_)
    fin_cases B
    · change α (coords χ p) • X 0 (coords χ p) = _
      rw [hα₀,one_smul,hX₀]
      rfl
    · change β (coords χ p) • X 0 (coords χ p) + γ (coords χ p) • X 1 (coords χ p) = _
      rw [hβ₀,hγ₀,zero_smul,zero_add,one_smul,hX₀]
      rfl
  · obtain ⟨q,hq,hy,rfl⟩ := region_point hz.1
    rw [rep_coords hy]
    exact hfe hy B
  · intro B
    refine (mem_iff_proj P hq hθ).mpr ((frame_injective hχ hy).injective ?_)
    have hp2 (Y : ℝ × E) : π (coords χ q) (π (coords χ q) Y) = π (coords χ q) Y := by
      obtain ⟨Z,rfl⟩ : ∃ Z, frame χ q Z = Y := ⟨_,frame_inverse hχ hy Y⟩
      rw [← hproj hq hy,← hproj hq hy]
      exact congrArg (frame χ q) ((P.laws hq hθ).proj_proj Z)
    rw [hproj hq hy,hfe hy]
    fin_cases B
    · change π _ (α _ • π _ _) = α _ • π _ _
      rw [map_smul,hp2]
    · change π _ (β _ • π _ _ + γ _ • π _ _) = β _ • π _ _ + γ _ • π _ _
      rw [map_add,map_smul,map_smul,hp2,hp2]
  · intro B C
    rw [← D.metricIn_frame hχ hy,hfe hy,hfe hy]
    exact hff hq hy hqW B C

end Curvature.Optical.PhaseSlab
