import Curvature.Optical.PreparedInitial.Basic

/-!
# Invertibility in every angular frame

The basis acts only on the two angular components. Since the
coordinate map is a continuous linear equivalence, the derivative
is invertible in one basis exactly when it is invertible in all.
-/

open Filter Set Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.PreparedInitial

open Angular (Sphere Space planeAt)

abbrev Frame (w : Sphere) := Basis (Fin 2) ℝ (planeAt w)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

variable {w : Sphere}

def coordinates (b : Frame w) : PhaseSpace w →ₗ[ℝ] Space where
  toFun z := WithLp.toLp 2 ![z.fst,z.snd (b 0),z.snd (b 1)]
  map_add' u v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  map_smul' c v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl

theorem coordinate_bijective (b : Frame w) : Function.Bijective (coordinates b) := by
  constructor
  · intro u v he
    have hc (i : Fin 3) := congrArg (fun z : Space => z i) he
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext (hc 0) ?_
    change u.snd = v.snd
    have h : u.snd.toLinearMap = v.snd.toLinearMap := by
      apply b.ext
      intro i
      fin_cases i
      · exact hc 1
      · exact hc 2
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v
  · intro z
    let d := b.constr ℝ ![z 1,z 2]
    refine ⟨WithLp.toLp 2 (z 0,d.toContinuousLinearMap),?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · change d (b 0) = z 1
      simp [d]
    · change d (b 1) = z 2
      simp [d]

def frameEquiv (b : Frame w) : PhaseSpace w ≃ₗ[ℝ] Space :=
  LinearEquiv.ofBijective (coordinates b) (coordinate_bijective b)

def chart (u : Space × Sphere → ℝ) (b : Frame w) := frameEquiv b ∘ phaseMap u w

theorem chart_apply (u : Space × Sphere → ℝ) (b : Frame w) (x : Space) :
    chart u b x = WithLp.toLp 2 ![u (x,w),angular u w x (b 0),angular u w x (b 1)] := rfl

private theorem post_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E ≃ₗ[ℝ] Space) (f : Space → E) (x : Space) :
    (fderiv ℝ (A ∘ f) x).IsInvertible ↔ (fderiv ℝ f x).IsInvertible := by
  let e := A.toContinuousLinearEquiv
  change (fderiv ℝ (e ∘ f) x).IsInvertible ↔ _
  rw [ContinuousLinearEquiv.comp_fderiv]
  constructor
  · intro h
    have H := ContinuousLinearMap.IsInvertible.comp
      (show e.symm.toContinuousLinearMap.IsInvertible from ⟨e.symm,rfl⟩) h
    rwa [← ContinuousLinearMap.comp_assoc,ContinuousLinearEquiv.coe_symm_comp_coe,
      ContinuousLinearMap.id_comp] at H
  · exact ContinuousLinearMap.IsInvertible.comp ⟨e,rfl⟩

theorem change_basis (u : Space × Sphere → ℝ) (b b' : Frame w) (x : Space) :
    (fderiv ℝ (chart u b) x).IsInvertible ↔ (fderiv ℝ (chart u b') x).IsInvertible := by
  let A := (frameEquiv b).symm.trans (frameEquiv b')
  have he : chart u b' = A ∘ chart u b := by
    funext y
    change frameEquiv b' _ = frameEquiv b' ((frameEquiv b).symm (frameEquiv b _))
    rw [LinearEquiv.symm_apply_apply]
  rw [he]
  exact (post_iff A (chart u b) x).symm

def Regular (u : Space × Sphere → ℝ) : Prop :=
  ∀ (x : Space) (w : Sphere), ∃ b : Frame w, (fderiv ℝ (chart u b) x).IsInvertible

theorem all_frames {u : Space × Sphere → ℝ} (h : Regular u) (x : Space) (b : Frame w) :
    (fderiv ℝ (chart u b) x).IsInvertible := by
  obtain ⟨b',hb⟩ := h x w
  exact (change_basis u b' b x).mp hb

theorem first_ne {u : Space × Sphere → ℝ} (h : Regular u) (x : Space) (w : Sphere) :
    Dx u w x ≠ 0 := by
  obtain ⟨b,hb⟩ := h x w
  let L := fderiv ℝ (chart u b) x
  let P := EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)
  let z : Space := WithLp.toLp 2 ![(1:ℝ),0,0]
  have hi : L.IsInvertible := hb
  have he : P (L (L.inverse z)) = 1 := by rw [hi.self_apply_inverse]; rfl
  have hd : DifferentiableAt ℝ (chart u b) x := by
    by_contra hn
    have hz : L = 0 := fderiv_zero_of_not_differentiableAt hn
    rw [hz,zero_apply,map_zero] at he
    exact zero_ne_one he
  have hr : Dx u w x = P.comp L :=
    (P.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  intro hz
  change P.comp L (L.inverse z) = 1 at he
  rw [← hr,hz,zero_apply] at he
  exact zero_ne_one he

end Curvature.Optical.PreparedInitial
