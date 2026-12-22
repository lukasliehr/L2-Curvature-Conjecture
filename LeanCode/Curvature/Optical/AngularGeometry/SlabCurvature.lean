import Curvature.Optical.AngularGeometry.Riemann
import Curvature.Optical.AngularGeometry.SlabCov

/-!
# The curvature of the slab

For `st:fm114-1:geometry`. The curvature at a point of the slab is read in the preferred chart
with one-sided derivatives. By the Ricci identity it is the same in every product chart. It is
the curvature of the normal product in the open time interior and the continuous limit at an
included endpoint.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin composeGamma)

/-! ### Curvature and changes of coordinates -/

namespace Change

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P Q : LocalMetric V Θ} {φ : V → V} {W : Set V}

omit [CompleteSpace V] in
/-- The metric on the part of the chart where the change is defined. -/
private def part (h : Change P Q φ W) : LocalMetric V Θ :=
  { P with
    U := W
    openU := h.isOpen
    smooth_g := P.smooth_g.mono (inter_subset_inter_right _ h.sub)
    symm := fun z hz => P.symm z ⟨hz.1,h.sub hz.2⟩
    invertible := fun z hz => P.invertible z ⟨hz.1,h.sub hz.2⟩ }

omit [CompleteSpace V] in
private theorem part_change (h : Change P Q φ W) : Change h.part Q φ W :=
  ⟨h.isOpen,Subset.rfl,h.smooth,h.slab,h.maps,h.angles,h.invertible,h.metric⟩

/-- Two fields correspond under the change of coordinates. -/
private structure Pair (h : Change P Q φ W) (Y Y' : V × Θ → V) : Prop where
  left : h.part.Smooth Y
  right : Q.Smooth Y'
  value : ∀ w ∈ P.S ∩ W, ∀ s ∈ P.Ξ, fderivWithin ℝ φ P.S w (Y (w,s)) = Y' (φ w,s)

private theorem Pair.cov {h : Change P Q φ W} {X X' Y Y' : V × Θ → V} (hY : h.Pair Y Y')
    (hX : h.Pair X X') :
    h.Pair (fun q => h.part.cov Y q (X q)) (fun q => Q.cov Y' q (X' q)) where
  left := (h.part.smooth_cov hY.left).apply hX.left
  right := (Q.smooth_cov hY.right).apply hX.right
  value w hw s hs := by
    rw [← hX.value w hw s hs]
    exact h.part_change.cov_eq hY.left hY.right hw hs (fun w hw => hY.value w hw s hs) _

private theorem constant (h : Change P Q φ W) (Y : V) :
    h.Pair (fun q => (fderivWithin ℝ φ P.S q.1).inverse Y) (fun _ => Y) where
  left := by
    have hs : ContDiffOn ℝ ∞ φ h.part.toPatch.K := h.smooth
    have hA : ContDiffOn ℝ ∞ (fderivWithin ℝ φ P.S) h.part.toPatch.K := by
      refine (hs.fderivWithin h.part.uniqueK (by simp)).congr fun z hz => ?_
      exact (fderivWithin_inter (h.isOpen.mem_nhds hz.2)).symm
    have hi : ContDiffOn ℝ ∞ (fun z => (fderivWithin ℝ φ P.S z).inverse) h.part.toPatch.K :=
      fun z hz => (h.invertible z hz).contDiffAt_map_inverse.comp_contDiffWithinAt z (hA z hz)
    exact (Patch.Smooth.lift (P := h.part.toPatch) hi).at Y
  right := .const Y
  value w hw s _ := (h.invertible w hw).self_apply_inverse Y

/-- The curvature operator does not depend on the chart. -/
theorem Rop_eq (h : Change P Q φ W) {z : V} {s : Θ} (hz : z ∈ P.S ∩ W) (hs : s ∈ P.Ξ)
    (X Y Z : V) : fderivWithin ℝ φ P.S z (P.Rop z X Y Z) = Q.Rop (φ z)
      (fderivWithin ℝ φ P.S z X) (fderivWithin ℝ φ P.S z Y) (fderivWithin ℝ φ P.S z Z) := by
  let A := fderivWithin ℝ φ P.S z
  have hi (v : V) : A.inverse (A v) = v := (h.invertible z hz).inverse_apply_self v
  have hX := h.constant (A X)
  have hY := h.constant (A Y)
  have hZ := h.constant (A Z)
  have hq : (z,s) ∈ h.part.R := ⟨hz,hs⟩
  have h₁ := LocalMetric.ricci_identity hZ.left hX.left hY.left hq
  have h₂ := LocalMetric.ricci_identity hZ.right hX.right hY.right (h.mem_target hz hs)
  have hc {Y₁ Y₂ : V × Θ → V} (hh : h.Pair Y₁ Y₂) (v : V) :
      A (h.part.cov Y₁ (z,s) v) = Q.cov Y₂ (φ z,s) (A v) :=
    h.part_change.cov_eq hh.left hh.right hz hs (fun w hw => hh.value w hw s hs) v
  have hv (v : V) : A ((fderivWithin ℝ φ P.S (z,s).1).inverse v) = v :=
    (h.invertible z hz).self_apply_inverse v
  have h₃ := congrArg A h₁
  rw [map_sub,map_sub,hc (hZ.cov hY),hc (hZ.cov hX),hc hZ,map_sub,hc hY,hc hX,hv,hv] at h₃
  rw [h₂] at h₃
  have h₄ : (h.part.Rop (z,s).1 : Lin V (Lin V (Lin V V))) = P.Rop z := rfl
  rw [h₄] at h₃
  change Q.Rop (φ z) (A X) (A Y) (A Z) =
    A (P.Rop z (A.inverse (A X)) (A.inverse (A Y)) (A.inverse (A Z))) at h₃
  rw [hi,hi,hi] at h₃
  exact h₃.symm

end Change

/-! ### The curvature operator of the slab -/

namespace NormalSlab

open ClosedData (coords)
open Slab (side coord change)

variable {J : Time.Domain} {E M Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- The curvature operator in a product chart, with derivatives within the slab. -/
def RopIn (D : NormalSlab J E M) (χ : OpenPartialHomeomorph M E) (z : ℝ × E) :
    Lin (ℝ × E) (Lin (ℝ × E) (Lin (ℝ × E) (ℝ × E))) :=
  (fderivWithin ℝ (D.ΓIn χ) (side J.carrier E) z + composeGamma (D.ΓIn χ z)) -
    (fderivWithin ℝ (D.ΓIn χ) (side J.carrier E) z + composeGamma (D.ΓIn χ z)).flip

/-- The curvature operator `R(X,Y)Z = [D_X,D_Y]Z - D_{[X,Y]}Z` at a point of the slab. -/
def Rop (D : NormalSlab J E M) (p : ℝ × M) :
    Lin (ℝ × E) (Lin (ℝ × E) (Lin (ℝ × E) (ℝ × E))) :=
  D.RopIn (preferred p) (coords (preferred p) p)

/-- The covariant curvature `R(X,Y,Z,U) = g(R(X,Y)U,Z)`. -/
def four (D : NormalSlab J E M) (p : ℝ × M) (X Y Z U : ℝ × E) : ℝ :=
  D.metric p (D.Rop p X Y U) Z

variable [IsManifold 𝓘(ℝ,E) ∞ M] (D : NormalSlab J E M) {χ : OpenPartialHomeomorph M E}
    {p : ℝ × M} {Ξ : Set Θ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chart_Rop [IsManifold 𝓘(ℝ,E) ∞ M] (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hΞ : IsOpen Ξ)
    (z : ℝ × E) :
    (D.chart hχ hΞ).Rop z = D.RopIn χ z := rfl

/-- The curvature operator in any product chart. -/
theorem Rop_frame (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hp : p.1 ∈ J.carrier)
    (hx : p.2 ∈ χ.source) (X Y Z : ℝ × E) : frame χ p (D.Rop p X Y Z) =
      D.RopIn χ (coords χ p) (frame χ p X) (frame χ p Y) (frame χ p Z) := by
  letI := FiniteDimensional.complete ℝ (ℝ × E)
  have hξ := preferred_atlas (E := E) p
  have hy := preferred_source (E := E) p
  have h := D.transition hξ hχ (isOpen_univ (X := ℝ))
  have hz : coords (preferred p) p ∈ side J.carrier E ∩
      univ ×ˢ ((preferred p).target ∩ (preferred p).symm ⁻¹' χ.source) :=
    ⟨⟨hp,mem_univ _⟩,mem_univ _,Slab.overlap hy hx⟩
  have hc : change (preferred p) χ (coords (preferred p) p) = coords χ p :=
    Slab.change_at hy _ _
  have hA (v : ℝ × E) : fderivWithin ℝ (change (preferred p) χ) (side J.carrier E)
      (coords (preferred p) p) v = frame χ p v := by
    have h := transition_frame (p := p) hξ hχ hp hy hx v
    rwa [frame_preferred] at h
  have he := h.Rop_eq hz (mem_univ (0:ℝ)) X Y Z
  change fderivWithin ℝ (change (preferred p) χ) (side J.carrier E) (coords (preferred p) p)
    (D.Rop p X Y Z) = D.RopIn χ (change (preferred p) χ (coords (preferred p) p))
      (fderivWithin ℝ (change (preferred p) χ) (side J.carrier E) (coords (preferred p) p) X)
      (fderivWithin ℝ (change (preferred p) χ) (side J.carrier E) (coords (preferred p) p) Y)
      (fderivWithin ℝ (change (preferred p) χ) (side J.carrier E) (coords (preferred p) p) Z) at he
  rwa [hA,hA,hA,hA,hc] at he

/-- The covariant curvature in any product chart. -/
theorem four_frame (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hp : p.1 ∈ J.carrier)
    (hx : p.2 ∈ χ.source) (hΞ : IsOpen Ξ) (X Y Z U : ℝ × E) :
    (D.chart hχ hΞ).four (coords χ p) (frame χ p X) (frame χ p Y) (frame χ p Z) (frame χ p U) =
      D.four p X Y Z U := by
  rw [LocalMetric.four,chart_Rop,← D.Rop_frame hχ hp hx]
  exact D.metricIn_frame hχ hx _ _

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem value_near {g g' : ℝ × E → Form (ℝ × E)} {x : ℝ × E} (he : g =ᶠ[𝓝 x] g')
    (X Y Z U : ℝ × E) :
    Chart.curvatureValue g x X Y Z U = Chart.curvatureValue g' x X Y Z U := by
  have hc : Chart.christoffel g =ᶠ[𝓝 x] Chart.christoffel g' := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    change g =ᶠ[𝓝 y] g' at hy
    rw [Chart.christoffel,Chart.christoffel,hy.eq_of_nhds,hy.fderiv_eq]
  rw [Chart.curvatureValue,Chart.curvatureValue,Chart.curvatureOp,Chart.curvatureOp,
    hc.eq_of_nhds,hc.fderiv_eq,he.eq_of_nhds]

open scoped NormalFoliation in
/-- In the open time interior this is the curvature of the normal product. -/
theorem four_ambient (hp : p.1 ∈ interior J.carrier) (X Y Z U : ℝ × E) :
    D.ambient.smooth.four ((⟨p.1,hp⟩,p.2) : times J × M) X Y Z U = D.four p X Y Z U := by
  have hχ := preferred_atlas (E := E) p
  have hx := preferred_source (E := E) p
  let s : times J := ⟨p.1,hp⟩
  let q : times J × M := (s,p.2)
  have hq : q ∈ (NormalFoliation.box s (preferred (E := E) p)).source := by
    rw [NormalFoliation.box_source]
    exact ⟨mem_univ _,hx⟩
  have hb := NormalFoliation.box_atlas s hχ
  have hd (v : ℝ × E) : Atlas.differential hb hq v = v :=
    (NormalFoliation.box_deriv s hχ hq v).trans (frame_preferred p v)
  have he : Atlas.coefficients (NormalFoliation.box s (preferred p)) D.ambient.metric
      =ᶠ[𝓝 (coords (preferred p) p)] D.metricIn (preferred p) := by
    filter_upwards [(NormalFoliation.box s (preferred p)).open_target.mem_nhds
      ((NormalFoliation.box s (preferred p)).map_source hq)] with w hw
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    exact (D.ambient.box_formula s hχ hw u v).trans (D.metricIn_apply _ w u v).symm
  have hz : coords (preferred p) p ∈ (D.chart hχ (isOpen_univ (X := ℝ))).interiorSet := by
    refine ⟨?_,mem_univ _,(preferred p).map_source hx⟩
    rw [show (D.chart hχ (isOpen_univ (X := ℝ))).S = J.carrier ×ˢ univ from rfl,interior_prod_eq]
    exact ⟨hp,by simp⟩
  have h₁ := D.four_frame hχ (interior_subset hp) hx (isOpen_univ (X := ℝ)) X Y Z U
  rw [LocalMetric.four_interior hz] at h₁
  simp only [frame_preferred] at h₁
  have h₂ := D.ambient.smooth.four_inChart hb hq X Y Z U
  rw [hd,hd,hd,hd] at h₂
  exact h₂.trans ((value_near he X Y Z U).trans h₁)

end NormalSlab
end Curvature.Optical.AngularGeometry
