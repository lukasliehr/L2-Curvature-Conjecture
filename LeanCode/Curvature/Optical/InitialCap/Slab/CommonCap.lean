import Curvature.Optical.InitialCap.Expansion.Situation
import Curvature.Optical.InitialCap.Slab.CommonChoices
import Curvature.Optical.InitialCap.Slab.GraphFrame
import Curvature.Optical.InitialCap.Slab.GraphRecord

/-!
# Common buffer and transported graph

Definition `depth:common-cap`. The input consists of a prepared buffer, whose cap size is at most
`η` and the threshold of Theorem `st:a19-angular-cap:traces`, of the maximal lapse equation at time
zero with limit one, and of transported graphs for both signs and all directions on the same normal
product. The theorems state what the definition derives from these records: the common preparation
at the actual size, the affine data at size zero, the initial values of the two signed phases, the
common oriented initial frame, the projected Hessian bound on the ball of radius `r₀` and the range
of the initial graph density.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere Space)
open Annulus (Parameters)
open StripSelection (Frame)
open Buffer (PreparedBuffer coefMatrix)
open Elliptic.ScalarChart (tensorSquare)
open NormalData (plus minus)
open Sharp (X)

set_option synthInstance.maxSize 3072

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Definition** `depth:common-cap`. The matrices `cap.h` and `cap.l` in the lapse equation are
those of `g(0)` and `k(0)` in the normal labels, by the buffer record. -/
structure CommonCap (P : CommonChoices p) (S h η : ℝ) where
  time : S ∈ Ioc (0:ℝ) 1
  size : η ∈ Ioc (0:ℝ) 1
  chart : h ∈ Icc (0:ℝ) (1/1000)
  /-- The prepared buffer. Its cap size `η_cap` is within the graph threshold by `cap_size`. -/
  buffer : PreparedBuffer P.toPreparation S h η P.I₀
  capSize : buffer.cap.d.η.toReal ≤ min (angularThreshold P.seed) η
  /-- The initial lapse is positive, solves `Δ_{g(0)}n₀ = |k(0)|²n₀` and tends to one. -/
  lapse_pos : ∀ x, 0 < buffer.slab.n (0,x)
  lapse_decay : Tendsto (fun x => buffer.slab.n (0,x)) (cocompact Space) (𝓝 1)
  lapse_equation : ∀ x, Harmonic.laplacian (chart_metric buffer.cap).riemannian
      (fun x => buffer.slab.n (0,x)) x =
    buffer.slab.n (0,x) * tensorSquare (chart_metric buffer.cap) buffer.cap.l x
  /-- The transported graphs with metric comparison `Λ` and bounds at `K₀`. -/
  graph : GraphRecord buffer.toBufferSlab buffer.plus P.K₀ h η

namespace CommonCap

variable {P : CommonChoices p} {S h η : ℝ} (D : CommonCap P S h η)

/-- The actual size `a = η_cap` of the cap. -/
def capSizeValue : ℝ := D.buffer.cap.d.η.toReal

local notation "U₀" => P.seed.U D.buffer.cap D.buffer.cap_size Frame.standard
local notation "C₀" => seedSlice P.seed D.buffer.cap D.buffer.cap_size Frame.standard

include D in
theorem zero_mem : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr D.time.1.le

/-- The size is the sum of the two norms on the unit ball, with
`0 ≤ a ≤ min(η,η_*)`, `η_* ≤ min(η₁,ε_g)` and `ε_g = min(ε_L,1,ε_*/(3C_p))`. -/
theorem size_spec : D.buffer.cap.d.η =
      Cap.integer (Weighted.vol (Extension.Classical.B 1)) 2
        (fun x => D.buffer.cap.d.g x - Extension.Classical.eSym) +
      Cap.integer (Weighted.vol (Extension.Classical.B 1)) 1 D.buffer.cap.d.k ∧
    D.capSizeValue ∈ Icc 0 (min η (angularThreshold P.seed)) ∧
    angularThreshold P.seed ≤ min p.η₁ P.seed.threshold ∧
    P.seed.threshold = min P.seed.strip.εL
      (min 1 (Parabolic.Continuation.Threshold.ε / (3*P.seed.strip.Cp))) :=
  ⟨D.buffer.size_spec.1,⟨ENNReal.toReal_nonneg,D.capSize.trans_eq (min_comm _ _)⟩,
    (angular_witness P.seed).1.2,P.seed.threshold_eq⟩

/-- The records give the common preparation `st:fg062-2:preparation` at the actual size. The choices
are those of the seed, the two pairs are the normalized pairs of the cap datum, the auxiliary pair
verifies (A1) at `(C_p,a)` for positive size, and the graph and the glued phase are the ones of the
seed, for every choice of rotations. -/
theorem preparation (F : Frame) :
    (1 ≤ P.seed.strip.Cdata ∧ √2 * P.seed.strip.Cdata ≤ P.seed.strip.Cp ∧
      Improvement.Witness p P.seed.strip.Cp P.seed.strip.D₀ P.seed.strip.CL P.seed.strip.CG
        P.seed.strip.εL) ∧
    (∀ x : Space, coefMatrix (D.buffer.slab.slice (0,x)) = D.buffer.cap.g₀ ((4:ℝ) • x) ∧
      coefMatrix (D.buffer.slab.k (0,x)) = (4:ℝ) • D.buffer.cap.k₀ ((4:ℝ) • x) ∧
      D.buffer.cap.g x =
        1 + p.cut.χ ((4:ℝ) • x) • (coefMatrix (D.buffer.slab.slice (0,x)) - 1) ∧
      D.buffer.cap.k x = Extension.Classical.project (D.buffer.cap.g x)
        (p.cut.χ ((4:ℝ) • x) • coefMatrix (D.buffer.slab.k (0,x)))) ∧
    (0 < D.capSizeValue →
      Continuity.Prepared P.seed.strip.Cp D.capSizeValue D.buffer.cap.g D.buffer.cap.k) ∧
    (∀ w, ∀ z ∈ Continuity.box 2, (P.seed.graph D.buffer.cap D.buffer.cap_size F).u
      ((P.seed.graph D.buffer.cap D.buffer.cap_size F).X w z,w) = z.1) ∧
    ∀ (x : Space) (w : Sphere), D.buffer.u (0,x,w) = ⟪x,w.val⟫ + P.seed.spatial.φ x *
      ((P.seed.graph D.buffer.cap D.buffer.cap_size F).u (x,w) - ⟪x,w.val⟫) := by
  obtain ⟨⟨h₁,h₂,-⟩,h₃,-⟩ := preparation_choices P.seed
  obtain ⟨-,-,-,-,h₄,-⟩ := preparation_graph P.seed D.buffer.cap D.buffer.cap_size F
  exact ⟨⟨h₁,h₂,h₃⟩,D.buffer.cap_pair,P.seed.prepared D.buffer.cap D.buffer.cap_size,h₄,
    D.buffer.seed_formula F⟩

/-- At size zero both pairs are `(I,0)` and the seed is `U₀(x,ω) = x·ω`. -/
theorem affine (hz : D.capSizeValue = 0) (x : Space) :
    (coefMatrix (D.buffer.slab.slice (0,x)) = 1 ∧ coefMatrix (D.buffer.slab.k (0,x)) = 0) ∧
    (D.buffer.cap.g x = 1 ∧ D.buffer.cap.k x = 0) ∧ ∀ w : Sphere, U₀ (x,w) = ⟪x,w.val⟫ := by
  obtain ⟨h₁,h₂,h₃⟩ := D.buffer.size_zero hz x
  exact ⟨h₁,h₂,fun w => (D.buffer.seed₀ x w).symm.trans (h₃ w)⟩

/-- The initial lapse in the notation of the cap estimates. -/
theorem initial_lapse : InitialLapse D.buffer.cap fun x => D.buffer.slab.n (0,x) where
  smooth := D.buffer.lapse_smooth.spatial D.zero_mem
  positive := D.lapse_pos
  decay := D.lapse_decay
  equation := D.lapse_equation

/-- The cap values are `u_-(0,x,ω) = U₀(x,ω)` and `u_+(0,x,ω) = -U₀(x,-ω)`. -/
theorem cap_values (x : Space) (w : Sphere) :
    D.buffer.u (0,x,w) = U₀ (x,w) ∧ D.buffer.plus (0,x,w) = -U₀ (x,-w) := by
  refine ⟨D.buffer.seed₀ x w,?_⟩
  rw [← D.buffer.seed₀ x (-w),D.buffer.pair 0 D.zero_mem x (-w),neg_neg,neg_neg]

/-- The signed phases satisfy `U_+(t,x,ω) = U_-(t,x,-ω) = -u_-(t,x,-ω)`. In particular the common
level `z` is the level `-z` of `U₀(·,-ω)` at time zero. -/
theorem signed_phases (w : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    (D.graph.branch plus w).d.U (t,x) = -D.buffer.u (t,x,-w) ∧
    (D.graph.branch minus (-w)).d.U (t,x) = -D.buffer.u (t,x,-w) ∧
    ∀ z, (D.graph.branch plus w).d.U (0,x) = z ↔ U₀ (x,-w) = -z := by
  have h (t : ℝ) (ht : t ∈ Icc 0 S) :
      (D.graph.branch plus w).d.U (t,x) = -D.buffer.u (t,x,-w) := by
    rw [(D.graph.signed w ht x).2,D.buffer.pair t ht x (-w),neg_neg,neg_neg]
  refine ⟨h t ht,(D.graph.signed (-w) ht x).1,fun z => ?_⟩
  rw [h 0 D.zero_mem,D.buffer.seed₀,neg_eq_iff_eq_neg]

/-- The two signed graphs `(+,ω,z)` and `(-,-ω,z)` have the same normals on the slab, and at time
zero the same labels, the same induced metric and the same frame `γ(0)^{-1/2}∂_y`, which is
positively oriented with `(T,N)` for both. -/
theorem signed_frames (w : Sphere) (z : ℝ) :
    (∀ t ∈ Icc 0 S, ∀ x : Space,
      (D.graph.branch plus w).d.V (t,x) = (D.graph.branch minus (-w)).d.V (t,x)) ∧
    (∀ y : X, (D.graph.branch plus w).x (0,z,y) = (D.graph.branch minus (-w)).x (0,z,y)) ∧
    (D.graph.branch plus w).P₀ z = (D.graph.branch minus (-w)).P₀ z ∧
    (∀ y i, Bootstrap.Root.frame ((D.graph.branch plus w).P₀ z) y i =
      Bootstrap.Root.frame ((D.graph.branch minus (-w)).P₀ z) y i) ∧
    (D.graph.branch plus w).Oriented z ∧ (D.graph.branch minus (-w)).Oriented z := by
  have H := D.graph.partner D.buffer.pair w
  exact ⟨fun t ht x => (H.normal ht x).2,fun y => H.point (z,y),H.plane z,
    fun y i => congrArg (fun b => b i) (H.frame z y).1,(D.graph.bounds plus w z).oriented,
    (D.graph.bounds minus (-w) z).oriented⟩

/-- Every level has one parallel frame with the initial values `γ(0)^{-1/2}∂_y`. It is orthonormal,
has positive determinant in the graph basis and positive orientation with `(T,N)`. -/
theorem parallel_frames (σ : NormalData.Sign) (w : Sphere) (z : ℝ) :
    ∃ H : Hodge.Setting S Space Space, H.toGeometry = (D.graph.branch σ w).geometry z ∧
      (∀ y, H.e 0 y = Bootstrap.Root.frame ((D.graph.branch σ w).P₀ z) y) ∧
      ∀ H' : Hodge.Setting S Space Space, H'.toGeometry = (D.graph.branch σ w).geometry z →
        (∀ y, H'.e 0 y = Bootstrap.Root.frame ((D.graph.branch σ w).P₀ z) y) →
          ∀ t ∈ Icc 0 S, ∀ y i, H'.e t y i = H.e t y i :=
  (D.graph.branch σ w).exists_setting z (D.graph.bounds σ w z).oriented

/-- The bound of Theorem `st:a19-angular-cap:traces`(1) for `Π₀∇^σd_ωN₀` on the levels of `U₀` in
the ball of radius `r₀`, at the actual size. -/
theorem angular_test (w : Sphere) (v : ℝ) (T : Section (C₀).u w v) :
    T.two ((C₀).angularLength w) (ball 0 P.capRadius) ≤
      ENNReal.ofReal (P.capCost * D.capSizeValue) :=
  le_self_add.trans (((angular_witness P.seed).2.2.2 D.buffer.cap D.buffer.cap_size Frame.standard
    contDiff_const (fun _ => one_pos) (D.capSize.trans (min_le_left _ _))).1.ball w v T 0 _
      P.capRadius_pos)

/-- The slice in the last bound has the initial metric and second form of the buffer and the seed
`U₀`, so `N₀` and `Π₀` are taken with the physical metric. -/
theorem angular_slice (x : Space) (w : Sphere) :
    (C₀).g x = coefMatrix (D.buffer.slab.slice (0,x)) ∧
    (C₀).k x = coefMatrix (D.buffer.slab.k (0,x)) ∧ (C₀).u (x,w) = D.buffer.u (0,x,w) :=
  ⟨(D.buffer.metric₀ x).symm,(D.buffer.second₀ x).symm,(D.buffer.seed₀ x w).symm⟩

/-- At time zero the graph density in the projection labels lies in `[Λ⁻¹,Λ]`. -/
theorem density_range (σ : NormalData.Sign) (w : Sphere) (z : ℝ) (y : X) :
    ((D.graph.branch σ w).geometry z).J (0,y) ∈ Icc P.par.Λ⁻¹ P.par.Λ :=
  (D.graph.branch σ w).density_range z y

end CommonCap
end Curvature.Optical.InitialCap
