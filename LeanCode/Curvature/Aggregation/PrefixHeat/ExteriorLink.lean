import Curvature.Aggregation.PrefixData.Exterior
import Curvature.Aggregation.PrefixData.Notation
import Curvature.Aggregation.PrefixHeat.SpatialJets
import Curvature.Aggregation.PrefixHeat.WaveLink

/-!
# The fields of the prepared product in the exterior normal form

For `st:fd147-3:exterior`. The exterior estimates of field (3) concern the Cartesian fields of the
product and the phase `u_-`. Every phase on the product with the values of `u_-` on the closed slab
has the remainder, the lapse, the wave coefficient and the components of `N` of this exterior phase
at each time of `[0,S]`, both caps included.
-/

open Set Manifold
open scoped ContDiff Manifold Matrix.Norms.Frobenius RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (coefMatrix)
open Optical.NormalData (minus momentum column_apply)
open Optical.Slab (side coord)
open Optical.SlabCalculus (Regular box ofNormal)
open PrefixHeat (normalForm components_apply wave_eq_box)

namespace PrefixHeat

/-- The wave operator depends only on the values in the closed slab. -/
theorem box_congr_side {J : Time.Domain} (D : NormalSlab J Space Space) {v w : ℝ × Space → ℝ}
    (h : EqOn v w (side J.carrier Space)) {p : ℝ × Space} (hp : p.1 ∈ J.carrier) :
    box D v p = box D w p := by
  let χ := chartAt Space p.2
  have h0 : EqOn (coord χ v) (coord χ w) (SlabCalculus.region J χ) :=
    fun z hz => h (x := (z.1,χ.symm z.2)) ⟨hz.1,mem_univ _⟩
  have h1 : EqOn (SlabCalculus.first J χ v) (SlabCalculus.first J χ w)
      (SlabCalculus.region J χ) := fun z hz => fderivWithin_congr h0 (h0 hz)
  have hz : p ∈ SlabCalculus.region J χ := ⟨hp,mem_univ _⟩
  have h2 : SlabCalculus.second J χ v p = SlabCalculus.second J χ w p :=
    fderivWithin_congr h1 (h1 hz)
  change (ofNormal D).waveIn _ χ v p = (ofNormal D).waveIn _ χ w p
  simp only [SlabCalculus.SlabMetric.waveIn,h1 hz,h2]

/-- The phase functions of a normal slab are regular of every order. -/
theorem phase_regular {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)
    (θ : Sphere) (m : ℕ) : Regular Space J m (P.phase θ) := fun χ hχ =>
  ((P.smooth_phase (mem_univ θ) χ hχ).of_le (by exact_mod_cast le_top)).mono
    fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _,hz.2⟩

end PrefixHeat

namespace PrefixData.Base

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε)
    {q : Exterior.Parameters} {z : ℝ} {e : ℕ → ℝ} (h : Exterior.Input q z (X.T.slab.cartesian e))
    {t : ℝ}

/-- The phase `u_-` with the Cartesian fields of the product, at the original scale. -/
abbrev flat : Exterior.ScaledPhase q.Λ 1 (3/2) X.S := Exterior.Phase.original h (X.phase_input e)

theorem flat_metric (ht : t ∈ Icc 0 X.S) (x : Space) :
    (X.flat h).g (t,x) = coefMatrix (X.T.slab.slice (t,x)) := X.T.slab.cartesian_spatial e ht x

theorem flat_lapse (t : ℝ) (x : Space) : (X.flat h).n (t,x) = X.T.slab.n (t,x) :=
  X.T.slab.cartesian_lapse e t x

/-- The increasing phase as a function. -/
theorem phase_function : X.phase.u = X.T.u minus := funext fun q => by
  change -(-1 * X.T.u minus (q.1,q.2.1,q.2.2)) = _
  rw [neg_one_mul,neg_neg]

variable {P : SpherePhase X.T.slab}
    (hP : ∀ (θ : Sphere) (q : ℝ × Space), q.1 ∈ Icc 0 X.S → P.phase θ q = X.T.u minus (q.1,q.2,θ))
include hP

/-- The remainder of the phase. -/
theorem flat_rho (ht : t ∈ Icc 0 X.S) :
    (fun z : Space × Sphere => P.u (t,z.1,z.2) - t - ⟪z.1,(z.2 : Space)⟫) =
      Exterior.Phase.rho (X.flat h) t := funext fun z =>
  congrArg (fun r => r - t - ⟪z.1,(z.2 : Space)⟫) (hP z.2 (t,z.1) ht)

/-- The null lapse of the phase. -/
theorem flat_b (ht : t ∈ Icc 0 X.S) : (fun z : Space × Sphere => P.b (t,z.1) z.2 - 1) =
    Exterior.Phase.lapse (X.flat h) t := funext fun z => by
  have h1 : P.b (t,z.1) z.2 = X.phase.b (t,z.1) z.2 := (agree_fields (P := P) (Q := X.phase)
    (p := (t,z.1))
      (fun q hq => (hP z.2 q hq).trans (congrFun X.phase_function (q.1,q.2,z.2)).symm) ht).2.1
  have h2 := (X.uniform.buffer minus).lapse_flat ht z.1 z.2
  have h3 : (X.uniform.buffer minus).u = X.T.u minus := X.phase_function
  rw [h3] at h2
  change P.b (t,z.1) z.2 - 1 = Exterior.Star.β ((X.flat h).g (t,z.1))⁻¹
    (momentum (X.T.u minus) t z.1 z.2) - 1
  rw [h1,X.flat_metric h ht]
  exact congrArg (· - 1) h2

/-- The wave coefficient of the phase. -/
theorem flat_wave (ht : t ∈ Icc 0 X.S) :
    (fun z : Space × Sphere => box X.T.slab (P.phase z.2) (t,z.1)) =
      Exterior.Phase.wave (X.flat h) t := funext fun z => by
  have h1 : EqOn (P.phase z.2) (Exterior.WaveFormula.phase (X.flat h) z.2)
      (side (Icc 0 X.S) Space) := fun q hq => hP z.2 q hq.1
  rw [PrefixHeat.box_congr_side X.T.slab h1 (p := (t,z.1)) ht]
  exact (wave_eq_box X.T.slab (X.flat h) (fun t _ x => X.flat_lapse h t x)
    (fun t ht x => X.flat_metric h ht x) z.2
      ((PrefixHeat.phase_regular P z.2 2).congr h1) ht z.1).symm

/-- The components `g_t(N,e_i)` in the frame `e_i = ∑_j (g_t^{-1/2})_{ji}∂_j` are
`-b⟪D_xu,g_t^{-1/2}e_i⟫`. -/
theorem flat_normal (ht : t ∈ Icc 0 X.S) (x : Space) (θ : Sphere) :
    (WithLp.toLp 2 fun i => X.T.slab.slice (t,x) (PhaseSlab.normal P (t,x) θ)
        (Initial.Continuity.frame (coefMatrix (X.T.slab.slice (t,x))) i) :
          EuclideanSpace ℝ (Fin 3)) =
      normalForm (Initial.Continuity.invRoot ((X.flat h).g (t,x)))
        (Exterior.Phase.lapse (X.flat h) t (x,θ) + 1)
        (Exterior.Phase.momentum (X.flat h) t (x,θ) + θ) := by
  have h1 : Exterior.Phase.lapse (X.flat h) t (x,θ) + 1 = P.b (t,x) θ := by
    rw [← congrFun (X.flat_b h hP ht) (x,θ)]
    exact sub_add_cancel _ _
  have h2 : Exterior.Phase.momentum (X.flat h) t (x,θ) + θ = momentum (X.T.u minus) t x θ :=
    sub_add_cancel _ _
  rw [h1,h2,X.flat_metric h ht]
  ext i
  set w := Initial.Continuity.frame (coefMatrix (X.T.slab.slice (t,x))) i with hw
  have h3 : X.T.slab.slice (t,x) (P.gradU (t,x) θ) w =
      fderiv ℝ (fun y => X.T.u minus (t,y,θ)) x w := by
    rw [PhaseSlab.grad_pair P (p := (t,x)) ht,PhaseSlab.dx,mvfderiv,mfderiv_eq_fderiv]
    exact congrArg (fun f : Space → ℝ => fderiv ℝ f x w) (funext fun y => hP θ (t,y) ht)
  have h4 : ⟪momentum (X.T.u minus) t x θ,w⟫ = fderiv ℝ (fun y => X.T.u minus (t,y,θ)) x w :=
    column_apply _ _
  change X.T.slab.slice (t,x) (-(P.b (t,x) θ • P.gradU (t,x) θ)) w =
    -(P.b (t,x) θ * ⟪momentum (X.T.u minus) t x θ,w⟫)
  rw [map_neg,map_smul,neg_apply,smul_apply,h3,h4,smul_eq_mul]

end PrefixData.Base

end Curvature.Aggregation
