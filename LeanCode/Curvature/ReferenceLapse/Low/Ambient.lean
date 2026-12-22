import Curvature.Optical.PhaseSlab.Norms
import Curvature.ReferenceLapse.NormalEquation

/-!
# The ambient derivative of the second form

For `st:reference-lapse:low:estimates`. The second form of the slices is extended by zero in each
normal slot and differentiated with the spacetime connection, one-sided at an included endpoint.
On slice vectors its derivative along the slice is `∇k`, with one normal slot it is `k²`, and along
the unit normal the maximal evolution leaves `-n⁻¹∇²n + Ric` and `-k(∇log n,·)`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalFoliation
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The covariant derivative of the extended second form on constant vectors. The first vector is
the direction. -/
def extendedD (n : ℝ × E → ℝ) (g : ℝ × E → Form (ℝ × E)) (z Z Y Y' : ℝ × E) : ℝ :=
  fderiv ℝ (k n g) z Z Y.2 Y'.2 - k n g z (christoffel g z Z Y).2 Y'.2 -
    k n g z Y.2 (christoffel g z Z Y').2

namespace Block

variable [FiniteDimensional ℝ E] {U : Set (ℝ × E)} {n : ℝ × E → ℝ} {h : ℝ × E → Form E}
    {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E} (B : Block U n h g) (hz : z ∈ U)

omit [FiniteDimensional ℝ E] in
theorem normal_snd (n : ℝ × E → ℝ) (z : ℝ × E) : (normal n z).2 = 0 := smul_zero _

include B hz

/-- Along the slice the normal turns by the shape operator. -/
theorem gamma_space_normal (u : E) :
    (christoffel g z (space u) (normal n z)).2 = -shape h (k n g) z u := by
  have hn := (B.positive z hz).ne'
  rw [normal,map_smul,B.ambient.christoffel_symm hz,B.gamma_time_space hz,Prod.smul_snd,
    Prod.snd_sub,Prod.smul_snd,Prod.smul_snd,normal_snd,smul_zero,zero_sub,smul_neg]
  change -((n z)⁻¹ • n z • shape h (k n g) z u) = _
  rw [smul_smul,inv_mul_cancel₀ hn,one_smul]

theorem gamma_normal_space (v : E) :
    (christoffel g z (normal n z) (space v)).2 = -shape h (k n g) z v := by
  rw [B.ambient.christoffel_symm hz,B.gamma_space_normal hz]

/-- The spatial part of the acceleration of the slices. -/
theorem gamma_normal_normal :
    (christoffel g z (normal n z) (normal n z)).2 = (n z)⁻¹ • grad h n z := by
  have hn := (B.positive z hz).ne'
  rw [show christoffel g z (normal n z) (normal n z) =
    (n z)⁻¹ • (n z)⁻¹ • christoffel g z (time E) (time E) by
      rw [normal,map_smul,map_smul,smul_apply],
    B.gamma_time_time hz,Prod.smul_snd,Prod.smul_snd,Prod.snd_add,Prod.smul_snd,Prod.smul_snd,
    normal_snd,smul_zero,zero_add]
  change (n z)⁻¹ • (n z)⁻¹ • n z • grad h n z = _
  rw [smul_smul (n z)⁻¹ (n z),inv_mul_cancel₀ hn,one_smul]

/-- On slice vectors the derivative is the one of the slice. -/
theorem extended_space (u v w : E) : extendedD n g z (space u) (space v) (space w) =
    (B.hypersurface z.1).db z.2 u v w := by
  have hs (a b : E) : (christoffel g z (space a) (space b)).2 = sliceGamma h z a b := by
    rw [B.gamma_space_space hz,Prod.snd_sub,Prod.smul_snd,normal_snd,smul_zero,sub_zero]
    rfl
  have hb : (B.hypersurface z.1).b =ᶠ[𝓝 z.2] slice (k n g) z.1 := by
    filter_upwards [(B.hypersurface z.1).metric.isOpen.mem_nhds hz] with y hy
    exact B.hypersurface_b (z := (z.1,y)) hy
  have hk := (B.k_smooth.contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  rw [extendedD,hs,hs,Hypersurface.Slice.db,hb.fderiv_eq,slice_derivative hk,
    B.hypersurface_b hz]
  rfl

/-- One normal slot along the slice. -/
theorem extended_space_left (u w : E) :
    extendedD n g z (space u) (normal n z) (space w) = square h (k n g) z u w := by
  rw [extendedD,B.gamma_space_normal hz,normal_snd,map_zero,map_zero,zero_apply,zero_apply,
    map_neg,neg_apply]
  change 0 - -(k n g z (shape h (k n g) z u) w) - 0 = _
  rw [B.shape_square hz]
  ring

theorem extended_space_right (u v : E) :
    extendedD n g z (space u) (space v) (normal n z) = square h (k n g) z u v := by
  rw [extendedD,B.gamma_space_normal hz,normal_snd,map_zero,map_zero,map_neg]
  change 0 - 0 - -(k n g z v (shape h (k n g) z u)) = _
  rw [B.k_symm hz,B.shape_square hz]
  ring

/-- Along the unit normal the corrections cancel the quadratic term of the maximal evolution. -/
theorem extended_normal (hv : ricci g z = 0) (hm : mean h (k n g) z = 0) (v w : E) :
    extendedD n g z (normal n z) (space v) (space w) =
      -((n z)⁻¹ * hessian h n z v w) + ricci (slice h z.1) z.2 v w := by
  have hn := (B.positive z hz).ne'
  rw [extendedD,B.gamma_normal_space hz,B.gamma_normal_space hz,map_neg,map_neg,neg_apply]
  change fderiv ℝ (k n g) z ((n z)⁻¹ • time E) v w - -(k n g z (shape h (k n g) z v) w) -
    -(square h (k n g) z v w) = _
  rw [map_smul,smul_apply,smul_apply,smul_eq_mul,B.adm hz hv,B.shape_square hz,hm]
  field_simp
  ring

theorem extended_normal_left (w : E) : extendedD n g z (normal n z) (normal n z) (space w) =
    -((n z)⁻¹ * k n g z (grad h n z) w) := by
  rw [extendedD,B.gamma_normal_normal hz,normal_snd,map_zero,map_zero,zero_apply,zero_apply,
    map_smul,smul_apply,smul_eq_mul]
  change 0 - (n z)⁻¹ * k n g z (grad h n z) w - 0 = _
  ring

theorem extended_normal_right (v : E) : extendedD n g z (normal n z) (space v) (normal n z) =
    -((n z)⁻¹ * k n g z (grad h n z) v) := by
  rw [extendedD,B.gamma_normal_normal hz,normal_snd,map_zero,map_zero,map_smul,smul_eq_mul]
  change 0 - 0 - (n z)⁻¹ * k n g z v (grad h n z) = _
  rw [B.k_symm hz]
  ring

omit [FiniteDimensional ℝ E] B hz in
/-- With both slots normal the derivative is zero. -/
theorem extended_zero (Z : ℝ × E) : extendedD n g z Z (normal n z) (normal n z) = 0 := by
  rw [extendedD,normal_snd,map_zero,map_zero,map_zero,zero_apply]
  ring

end Block
end Curvature.NormalFoliation

namespace Curvature.ReferenceLapse
open Atlas (coefficients_apply differential)
open Chart (Form Lin slotAction slotAction_apply christoffel)
open Harmonic (X)
open NormalEquation (Extends)
open NormalFoliation (k extendedD)
open Optical.AngularGeometry (NormalSlab region_point two)
open Optical.AngularGeometry.NormalSlab
open Optical.ClosedData (coords)
open Optical.Slab (side)

local notation "I" => 𝓘(ℝ,X)

/-- A form on the slice as a tensor on the slab which is zero in normal slots. -/
def extend : Form X →L[ℝ] (ℝ × X) [×2]→L[ℝ] ℝ :=
  two.comp ((ContinuousLinearMap.compL ℝ (ℝ × X) (Lin X ℝ) (Lin (ℝ × X) ℝ)
    ((ContinuousLinearMap.snd ℝ ℝ X).precomp ℝ)).comp
      ((ContinuousLinearMap.compL ℝ (ℝ × X) X (Lin X ℝ)).flip (.snd ℝ ℝ X)))

theorem extend_apply (A : Form X) (m : Fin 2 → ℝ × X) : extend A m = A (m 0).2 (m 1).2 := rfl

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    (D : NormalSlab J X M)

/-- The second form of the slices, extended by zero in each normal slot. -/
def extendedSecond (p : ℝ × M) : (ℝ × X) [×2]→L[ℝ] ℝ := extend (D.k p)

/-- The derivative `𝐃k` of the extended second form. The first slot is the direction. -/
def ambientDerivative (p : ℝ × M) : (ℝ × X) [×3]→L[ℝ] ℝ :=
  (D.covT p (extendedSecond D)).uncurryLeft

/-- The length of `𝐃k` in the observer metric `g + 2T♭⊗T♭`. -/
def ambientLength (p : ℝ × M) : ℝ := Optical.PhaseSlab.size D p (ambientDerivative D p)

/-- The extension is zero when one of the slots is normal. -/
theorem extendedSecond_normal (p : ℝ × M) (X' : ℝ × X) :
    extendedSecond D p ![D.T p,X'] = 0 ∧ extendedSecond D p ![X',D.T p] = 0 := by
  constructor
  · change D.k p 0 X'.2 = 0
    rw [map_zero,zero_apply]
  · change D.k p X'.2 0 = 0
    rw [map_zero]

/-- On slice vectors it is the second form. -/
theorem extendedSecond_slice (p : ℝ × M) (u v : X) :
    extendedSecond D p ![((0:ℝ),u),((0:ℝ),v)] = D.k p u v := rfl

variable {D} [IsManifold I ∞ M] {χ : OpenPartialHomeomorph M X} {W : Set (ℝ × X)} {n : ℝ × X → ℝ}
    {h : ℝ × X → Form X} {g : ℝ × X → Form (ℝ × X)} {z : ℝ × X} {p : ℝ × M}

/-- The extended second form in a chart is the extension of the one of a block. -/
theorem extended_block (e : Extends D χ W n h g) : EqOn (fun y => extend (k n g y))
    (repT χ (extendedSecond D)) (side J.carrier X ∩ W) := fun y hy => by
  have ht := e.mem_target hy
  obtain ⟨q,hq,hx,rfl⟩ := region_point (J := J) (χ := χ) (z := y) ⟨hy.1,mem_univ _,ht.2⟩
  refine ContinuousMultilinearMap.ext fun m => ?_
  obtain ⟨m',rfl⟩ : ∃ m' : Fin 2 → ℝ × X, m = fun i => frame χ q (m' i) :=
    ⟨fun i => (frame χ q).inverse (m i),funext fun i => (frame_inverse e.atlas hx _).symm⟩
  rw [repT_apply e.atlas hx,extend_apply,e.second hy]
  refine (coefficients_apply e.atlas hx _ _ _).trans ?_
  simp only [frame_apply e.atlas hx,ContinuousLinearEquiv.symm_apply_apply]
  rfl

omit [IsManifold I ∞ M] in
theorem extended_smooth (e : Extends D χ W n h g) :
    ContDiffOn ℝ ∞ (fun y => extend (k n g y)) W := extend.contDiff.comp_contDiffOn e.block.k_smooth

/-- The extended second form is smooth up to the included endpoints. -/
theorem extendedSecond_smooth (D : NormalSlab J X M) : SmoothTensor J (extendedSecond D) := by
  intro χ hχ z hz
  obtain ⟨W,n,h,g,hW,e⟩ := NormalEquation.exists_extension D hχ (z := z) ⟨hz.1.1,hz.2.2⟩
  have hs := (extended_smooth e).contDiffAt (e.block.isOpen.mem_nhds hW)
  have hn : repT χ (extendedSecond D) =ᶠ[𝓝[region J χ] z] fun y => extend (k n g y) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (e.block.isOpen.mem_nhds hW)]
      with y hy hy' using (extended_block e ⟨hy.1,hy'⟩).symm
  exact hs.contDiffWithinAt.congr_of_eventuallyEq hn (extended_block e ⟨hz.1,hW⟩).symm

/-- The derivative of the extended second form is computed in a block. -/
theorem ambient_block (e : Extends D χ W n h g) (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source)
    (hz : coords χ p ∈ W) (m : Fin 3 → ℝ × X) : ambientDerivative D p m =
      extendedD n g (coords χ p) (frame χ p (m 0)) (frame χ p (m 1)) (frame χ p (m 2)) := by
  have hs : coords χ p ∈ side J.carrier X ∩ W := ⟨⟨hp,mem_univ _⟩,hz⟩
  have hk := (e.block.k_smooth.contDiffAt (e.block.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hd : fderiv ℝ (fun y => extend (k n g y)) (coords χ p) =
      extend.comp (fderiv ℝ (k n g) (coords χ p)) :=
    (extend.hasFDerivAt.comp _ hk.hasFDerivAt).fderiv
  rw [ambientDerivative,ContinuousLinearMap.uncurryLeft_apply,
    D.covT_chart (extendedSecond_smooth D) e.atlas hp hx,covTIn,
    e.within (extended_block e) (extended_smooth e) hs,e.connection hs,← extended_block e hs,hd,
    sub_apply,sub_apply]
  change extend (fderiv ℝ (k n g) (coords χ p) (frame χ p (m 0))) _ -
    slotAction (E := ℝ × X) 2 (christoffel g (coords χ p) (frame χ p (m 0)))
      (extend (k n g (coords χ p))) _ = _
  rw [slotAction_apply,Fin.sum_univ_two]
  simp only [extend_apply,Function.update_self,Function.update_of_ne (show (0:Fin 2) ≠ 1 by decide),
    Function.update_of_ne (show (1:Fin 2) ≠ 0 by decide),Fin.tail]
  exact sub_add_eq_sub_sub _ _ _

end Curvature.ReferenceLapse
