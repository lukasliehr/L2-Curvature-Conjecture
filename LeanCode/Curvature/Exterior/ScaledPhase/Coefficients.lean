import Curvature.Exterior.ScaledPhase.Basic

/-!
# Coefficients and speed of the scaled Hamiltonian

For `st:fd094-2:scaled-phase`, pull back the local extensions along
the dilation between the two closed intervals. The speed estimate in
`st:fd094-2:symbol-jets` needs no lower bound for the length of a
nonzero momentum.
-/

open Filter Metric Set
open scoped ContDiff Topology Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.ScaledPhase

open Angular (Space)
open Einstein (Mat)
open Optical.Slab (side Smooth Germ)
open Optical.PositiveMaps (pack)

theorem reindex {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {I J : Set ℝ} {a : ℝ × E → ℝ × F} {f : ℝ × F → G} {x : ℝ × E}
    (ha : ContDiff ℝ ∞ a) (hm : MapsTo a (side J E) (side I F))
    (hg : Germ I f (a x)) : Germ J (f ∘ a) x := by
  obtain ⟨U,g,ho,hx,hs,he⟩ := hg
  exact ⟨a ⁻¹' U,g ∘ a,ho.preimage ha.continuous,hx,
    hs.comp ha.contDiffOn (fun _ hy => hy),
    he.comp_tendsto (ha.continuous.continuousWithinAt.tendsto_nhdsWithin hm)⟩

variable {Λ R R₀ S s : ℝ} (d : ScaledPhase Λ R R₀ S)

theorem rescale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × Space → F} (hf : Smooth (Icc 0 S) f) :
    Smooth d.J (fun z : ℝ × Space => f (R*z.1,R • z.2)) := by
  let a := fun z : ℝ × Space => (R*z.1,R • z.2)
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have hm : MapsTo a (side d.J Space) (side (Icc 0 S) Space) :=
    fun _ hz => ⟨d.scaled_time hz.1,mem_univ _⟩
  exact fun z hz => reindex (x := z) ha hm (hf _ (hm hz))

theorem smooth_a : Smooth d.J (fun z : ℝ × Space => d.a z.1 z.2) :=
  d.rescale d.smooth_n

theorem smooth_h : Smooth d.J (fun z : ℝ × Space => d.h z.1 z.2) :=
  d.rescale d.smooth_g

theorem smooth_G : Smooth d.J (fun z : ℝ × Space => d.G z.1 z.2) := by
  intro z hz
  have ho : IsOpen {A : Mat 3 | A.det ≠ 0} :=
    isOpen_ne_fun continuous_id.matrix_det continuous_const
  exact (d.smooth_h z hz).postcomp (a := fun A => A⁻¹) hz ho (d.h_pos hz.1 z.2).det_pos.ne'
    (MatrixBounds.smooth_inverse contDiffOn_id fun _ h => h)

theorem μ_pos (hs : s ∈ d.J) (Y : Space) {P : Space} (hP : P ≠ 0) :
    0 < Star.μ (d.G s Y) P := Star.μ_pos (d.G_pos hs Y) hP

theorem velocity_formula (hs : s ∈ d.J) (Y : Space) {P : Space} (hP : P ≠ 0) :
    d.V s Y P = -(d.a s Y / √(Star.μ (d.G s Y) P)) • euclideanOperator (d.G s Y) P := by
  let A := Einstein.symmetric (d.G s Y) (d.h_symmetric hs Y).inv
  have he : _root_.gradient (d.H s Y) P =
      (d.a s Y / √(Star.μ (d.G s Y) P)) • euclideanOperator (d.G s Y) P := by
    apply (InnerProductSpace.toDual ℝ Space).injective
    rw [toDual_gradient]
    exact Optical.PositiveMaps.gradient (z := pack A (d.a s Y) P) (d.μ_pos hs Y hP)
  rw [V,he,neg_smul]

theorem speed (hs : s ∈ d.J) (Y : Space) {P : Space} (hP : P ≠ 0) :
    ‖d.V s Y P‖ ≤ √Λ := by
  have hμ := d.μ_pos hs Y hP
  have hl := zero_le_one.trans d.ellipticity
  have ha : 0 ≤ d.a s Y := le_trans (by norm_num) (d.a_bounds hs Y).1
  rw [d.velocity_formula hs Y hP,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ (Real.sqrt_pos.mpr hμ)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (d.a_bounds hs Y).2).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hl,Real.sq_sqrt hμ.le]
  exact PhaseInverse.vector (d.h_symmetric hs Y) (d.h_bounds hs Y) d.ellipticity P

end Curvature.Exterior.ScaledPhase
