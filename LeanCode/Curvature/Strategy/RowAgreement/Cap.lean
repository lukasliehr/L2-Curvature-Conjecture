import Curvature.Optical.Buffer.Angular.ShearHessian
import Curvature.Optical.MassiveShear.NormalBounds
import Curvature.Strategy.RowAgreement.Rows

/-!
# The rows on the initial cap

On the cap alone two transported data share the slice metric, the second form and the signed phases,
but not the lapse. Then `b = |∇v|⁻¹` and `V = b∇v` agree, and
`χ(Y,Z) = -k(Y,Z) - b Hess(-v)(Y,Z)`, `ζ(Y) = k(V,Y) + Y(log b)` on the common screen planes. So
the screen lengths of `χ, ζ`, the trace `τ` and `b - 1` agree, and with them the rows at time zero,
where all time integrals vanish.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.RowAgreement

open Angular (Space Sphere)
open Bel.Null (Index)
open Chart (christoffel)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.AngularGeometry.PositivePhase
open Optical.Buffer (hessForm spatialHess sliceProj proj_slice chi_slice)
open Optical.MassiveShear (somePair_pair)
open Optical.NormalData (Event Sign column momentum)
open Provisional

variable {S S' : ℝ}

private theorem zero_mem (T : TransportedDatum S) (x : Space) : (((0:ℝ),x) : Event).1 ∈ Icc 0 S :=
  left_mem_Icc.mpr T.pos.le

namespace PrefixAgree

variable {T : TransportedDatum S} {T' : TransportedDatum S'} {r : ℝ} (h : PrefixAgree T T' r)
    (σ : Sign) (θ : Sphere) (x : Space)
include h

theorem cap_metric : T.slab.h 0 = T'.slab.h 0 := h.metric 0 (left_mem_Icc.mpr h.nonneg)

theorem cap_slice : T.slab.slice (0,x) = T'.slab.slice (0,x) := congrFun h.cap_metric x

theorem cap_phase : T.v σ (0,x) θ = T'.v σ (0,x) θ :=
  h.phase σ 0 (left_mem_Icc.mpr h.nonneg) x θ

theorem cap_momentum : T.momentum σ (0,x) θ = T'.momentum σ (0,x) θ :=
  congrArg (fun f : Space → ℝ => fderiv ℝ f x) (funext fun y => h.cap_phase σ θ y)

theorem cap_b : T.b σ (0,x) θ = T'.b σ (0,x) θ := by
  rw [TransportedDatum.b,TransportedDatum.b,TransportedDatum.raised,TransportedDatum.raised,
    h.cap_momentum σ θ x,h.cap_slice x]

theorem cap_V : T.V σ (0,x) θ = T'.V σ (0,x) θ := by
  rw [TransportedDatum.V,TransportedDatum.V,h.cap_b σ θ x,TransportedDatum.raised,
    TransportedDatum.raised,h.cap_momentum σ θ x,h.cap_slice x]

theorem cap_normal : PhaseSlab.normal (T.phase σ) (0,x) θ =
    PhaseSlab.normal (T'.phase σ) (0,x) θ :=
  (congrArg Prod.snd (T.phase_N (zero_mem T x))).trans ((h.cap_V σ θ x).trans
    (congrArg Prod.snd (T'.phase_N (zero_mem T' x))).symm)

theorem cap_proj (v : Space) : sliceProj (T.phase σ) θ (0,x) v =
    sliceProj (T'.phase σ) θ (0,x) v := by
  rw [sliceProj,sliceProj,h.cap_normal σ θ x,h.cap_slice x]

/-- The Hessians of the phase for the slice metric agree. -/
theorem cap_hess : spatialHess (T.phase σ) θ (0,x) = spatialHess (T'.phase σ) θ (0,x) := by
  have h₁ (y : Space) : momentum (T.phase σ).u 0 y θ = momentum (T'.phase σ).u 0 y θ :=
    congrArg (fun f : Space → ℝ => column (fderiv ℝ f y))
      (funext fun z => congrArg Neg.neg (h.cap_phase σ θ z))
  have h₂ : (fun y : Space => T.slab.slice (0,y)) = fun y => T'.slab.slice (0,y) :=
    funext h.cap_slice
  change hessForm (fderiv ℝ (fun y => momentum (T.phase σ).u 0 y θ) x)
      (momentum (T.phase σ).u 0 x θ) (christoffel (fun y => T.slab.slice (0,y)) x) =
    hessForm (fderiv ℝ (fun y => momentum (T'.phase σ).u 0 y θ) x)
      (momentum (T'.phase σ).u 0 x θ) (christoffel (fun y => T'.slab.slice (0,y)) x)
  rw [h₁ x,h₂,funext h₁]

/-- The null second form on slice vectors. -/
theorem cap_chi (v w : Space) : ((T.phase σ).jet (0,x) θ).chi (0,v) (0,w) =
    ((T'.phase σ).jet (0,x) θ).chi (0,v) (0,w) := by
  rw [chi_slice (zero_mem T x) (T.phase σ) θ v w,chi_slice (zero_mem T' x) (T'.phase σ) θ v w,
    h.cap_hess σ θ x,h.cap_proj σ θ x v,h.cap_proj σ θ x w,T.phase_b (zero_mem T x),
    T'.phase_b (zero_mem T' x),h.cap_b σ θ x,h.second x]

/-- The torsion on slice vectors. -/
theorem cap_zeta (v : Space) : ((T.phase σ).jet (0,x) θ).zeta (0,v) =
    ((T'.phase σ).jet (0,x) θ).zeta (0,v) := by
  have h₁ {R : ℝ} (U : TransportedDatum R) : ((U.phase σ).jet (0,x) θ).zeta (0,v) =
      U.slab.k (0,x) (PhaseSlab.normal (U.phase σ) (0,x) θ) (sliceProj (U.phase σ) θ (0,x) v) +
        mvfderiv 𝓘(ℝ,Space) (fun y => Real.log (U.b σ (0,y) θ)) x
          (sliceProj (U.phase σ) θ (0,x) v) := by
    have h₂ : ((U.phase σ).jet (0,x) θ).proj (0,v) = (0,sliceProj (U.phase σ) θ (0,x) v) :=
      proj_slice (U.phase σ) θ v
    have h₃ : (fun y => (U.phase σ).logb θ (0,y)) = fun y => Real.log (U.b σ (0,y) θ) :=
      funext fun y => congrArg Real.log (U.phase_b (zero_mem U y))
    rw [Jet.zeta_apply,Jet.kappa_apply,h₂]
    refine congrArg₂ (· + ·) rfl ?_
    refine (PhaseSlab.diff_slice ((U.phase σ).smooth_logb (mem_univ θ)) (zero_mem U x) U.slab
      _).trans ?_
    rw [← h₃]
  have h₂ : (fun y => Real.log (T.b σ (0,y) θ)) = fun y => Real.log (T'.b σ (0,y) θ) :=
    funext fun y => congrArg Real.log (h.cap_b σ θ y)
  rw [h₁ T,h₁ T',h.cap_normal σ θ x,h.cap_proj σ θ x v,h.second x,h₂]

omit h in
private theorem plane_iff {R : ℝ} (U : TransportedDatum R) (X : ℝ × Space) :
    X ∈ (U.phase σ).plane (0,x) θ ↔ X.1 = 0 ∧ U.momentum σ (0,x) θ X.2 = 0 := by
  rw [(U.phase σ).plane_proj (zero_mem U x) (mem_univ θ),
    ← PhaseSlab.mem_iff_proj (U.phase σ) (zero_mem U x) (mem_univ θ),
    U.mem_screen_iff (zero_mem U x)]

/-- The orthonormal pairs of the screen planes agree. They consist of slice vectors. -/
theorem cap_pair {e : Index → ℝ × Space} (he : (T.phase σ).ScreenPair (0,x) θ e) :
    (∀ a, (e a).1 = 0) ∧ (T'.phase σ).ScreenPair (0,x) θ e := by
  have h₁ (a) := (plane_iff σ θ x T (e a)).mp (he.mem a)
  refine ⟨fun a => (h₁ a).1,fun a => (plane_iff σ θ x T' (e a)).mpr ⟨(h₁ a).1,?_⟩,fun a c => ?_⟩
  · rw [← h.cap_momentum σ θ x]
    exact (h₁ a).2
  · have h₂ := he.pair a c
    rw [PhaseSlab.metric_slice,(h₁ a).1,mul_zero,zero_mul,zero_add,h.cap_slice x] at h₂
    rw [PhaseSlab.metric_slice,(h₁ a).1,mul_zero,zero_mul,zero_add]
    exact h₂

/-- The screen length of χ, the screen length of ζ and the trace τ agree on the cap. -/
theorem cap_sizes :
    (T.phase σ).size (0,x) θ (chiField T σ θ (0,x)) =
        (T'.phase σ).size (0,x) θ (chiField T' σ θ (0,x)) ∧
      (T.phase σ).size (0,x) θ (zetaField T σ θ (0,x)) =
        (T'.phase σ).size (0,x) θ (zetaField T' σ θ (0,x)) ∧
      PhaseSlab.tau (T.phase σ) (0,x) θ = PhaseSlab.tau (T'.phase σ) (0,x) θ := by
  have hp := zero_mem T x
  have hp' := zero_mem T' x
  have he := somePair_pair (P := T.phase σ) hp (mem_univ θ)
  set e := (T.phase σ).somePair (0,x) θ
  obtain ⟨h₀,he'⟩ := h.cap_pair σ θ x he
  have h₁ (a) : e a = (0,(e a).2) := Prod.ext (h₀ a) rfl
  have hχ (a c : Index) : ((T.phase σ).jet (0,x) θ).chi (e a) (e c) =
      ((T'.phase σ).jet (0,x) θ).chi (e a) (e c) := by
    rw [h₁ a,h₁ c]
    exact h.cap_chi σ θ x _ _
  have hζ (a : Index) : ((T.phase σ).jet (0,x) θ).zeta (e a) =
      ((T'.phase σ).jet (0,x) θ).zeta (e a) := by
    rw [h₁ a]
    exact h.cap_zeta σ θ x _
  refine ⟨?_,?_,?_⟩
  · refine (he.size_two hp (mem_univ θ) _).trans (Eq.trans ?_
      (he'.size_two hp' (mem_univ θ) _).symm)
    simp only [hχ]
  · refine (he.size_one hp (mem_univ θ) _).trans (Eq.trans ?_
      (he'.size_one hp' (mem_univ θ) _).symm)
    simp only [hζ]
  · have hf {R : ℝ} (U : TransportedDatum R) (hu : (U.phase σ).ScreenPair (0,x) θ e) :
        PhaseSlab.tau (U.phase σ) (0,x) θ = ∑ a, ((U.phase σ).jet (0,x) θ).chi (e a) (e a) :=
      PhaseSlab.ScreenFrame.tau (zero_mem U x) (mem_univ θ)
        ⟨fun a => (PhaseSlab.mem_iff_proj (U.phase σ) (zero_mem U x) (mem_univ θ)).mpr
          (((U.phase σ).plane_proj (zero_mem U x) (mem_univ θ)).mp (hu.mem a)),hu.pair⟩
    rw [hf T he,hf T' he']
    simp only [hχ]

theorem cap_area (c : ℝ) : faceArea T σ θ c 0 = faceArea T' σ θ c 0 :=
  sectionArea_congr (zero_mem T 0) (zero_mem T' 0) (mem_univ θ) h.cap_metric
    (fun y => congrArg Neg.neg (h.cap_phase σ θ y)) (-c)

omit σ θ x in
/-- The three rows agree at time zero. -/
theorem runningRow_zero (i : Fin 3) : runningRow T i 0 = runningRow T' i 0 := by
  have h₁ : runningRow T 1 0 = runningRow T' 1 0 := by
    rw [runningRow_cap,runningRow_cap]
    refine iSup_congr fun σ => iSup_congr fun θ => iSup_congr fun c => ?_
    have hc (q : ℝ≥0∞) : capNorm T σ θ c q (chiField T σ θ) =
        capNorm T' σ θ c q (chiField T' σ θ) := by
      rw [capNorm,capNorm,h.cap_area σ θ c]
      exact congrArg (fun f : Space → ℝ => eLpNorm f q (faceArea T' σ θ c 0))
        (funext fun x => (h.cap_sizes σ θ x).1)
    have hz (q : ℝ≥0∞) : capNorm T σ θ c q (zetaField T σ θ) =
        capNorm T' σ θ c q (zetaField T' σ θ) := by
      rw [capNorm,capNorm,h.cap_area σ θ c]
      exact congrArg (fun f : Space → ℝ => eLpNorm f q (faceArea T' σ θ c 0))
        (funext fun x => (h.cap_sizes σ θ x).2.1)
    simp only [hc,hz,h.cap_phase σ θ,(h.cap_sizes σ θ _).2.2,h.cap_b σ θ]
  have h₂ := Provisional.runningRow_zero T
  have h₃ := Provisional.runningRow_zero T'
  fin_cases i
  exacts [h₂.1.trans h₃.1.symm,h₁,h₂.2.trans h₃.2.symm]

end PrefixAgree

end Curvature.Strategy.RowAgreement
