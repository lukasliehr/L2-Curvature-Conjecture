import Curvature.Dispersive.Phase.Angular
import Curvature.Dispersive.Phase.Slab
import Curvature.Measure.Coarea

/-!
# Phase families and the dispersive hypotheses

Definition `st:dispersive:setting` (S3), (S4). A phase family is one function on
the product of the slab with the sphere, smooth by local extension in all
variables. The fields b, N, L and the Gram form are computed from it. For fixed p
the vectors N(p,ω) lie in the single space `TangentSpace I p`, so their angular
derivative needs no connection. Conditions (D1) to (D5) are separate predicates of
a set K of times. They are vacuous for K empty.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Dispersive

open Angular (Sphere Space planeAt)
open Coarea (sliceGradient vectorLength)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M]

/-- A phase family on a time slab, (S3). The spacetime derivatives are taken at
fixed angle. -/
structure PhaseFamily (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (g : BilinearField I M) (J : Time.Domain) (t : M → ℝ)
    (P : J → Type*) [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    (j : ∀ r, P r → M) (o : DivCurl.TimeOrientation I g) (u : M × Sphere → ℝ) : Prop
    extends TimeSlab (V := V) I g J t P j o where
  smooth_u : SmoothScalar (I.prod (𝓡 2)) u
  null : ∀ p θ, g p (gradient I g (fun q => u (q,θ)) p) (gradient I g (fun q => u (q,θ)) p) = 0
  negative : ∀ p θ, mvfderiv I (fun q => u (q,θ)) p (normal I g t p) < 0

/-- The Euclidean product of ℝ with the tangent plane, the target of the optical map. -/
abbrev Target (θ : Sphere) := WithLp 2 (ℝ × planeAt θ)

namespace PhaseFamily

variable {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {u : M × Sphere → ℝ}
    (h : PhaseFamily (V := V) I g J t P j o u)

local notation "Y" => PhaseFamily (V := V) I g J t P j o u

/-- The lapse of the clock. -/
abbrev n (_h : Y) := lapse I g t

/-- The future unit normal. -/
abbrev T (_h : Y) := normal I g t

def Tu (_h : Y) (p : M) (θ : Sphere) : ℝ := mvfderiv I (fun q => u (q,θ)) p (normal I g t p)

/-- The gradient of u(·,ω) on the slice through p, as an ambient vector. -/
def grad (_h : Y) (p : M) (θ : Sphere) : TangentSpace I p :=
  sliceGradient I g t (fun q => u (q,θ)) p

def b (p : M) (θ : Sphere) : ℝ := -(h.Tu p θ)⁻¹

def N (p : M) (θ : Sphere) : TangentSpace I p := h.b p θ • h.grad p θ

def L (p : M) (θ : Sphere) : TangentSpace I p := h.T p + h.N p θ

/-- The angular differential of b at a fixed point. -/
def db (p : M) (θ : Sphere) : planeAt θ →L[ℝ] ℝ := angularD (h.b p) θ

/-- The angular differential of N, with values in the tangent space at p. -/
def dN (p : M) (θ : Sphere) : planeAt θ →L[ℝ] TangentSpace I p :=
  angularD (F := E) (h.N p) θ

/-- The angular Gram form of the unit normals. -/
def Gram (p : M) (θ : Sphere) (v w : planeAt θ) : ℝ := g p (h.dN p θ v) (h.dN p θ w)

/-- The function f_v = d_ωu[v] on the slab. -/
def label (_h : Y) (θ : Sphere) (v : planeAt θ) (p : M) : ℝ := angularD (fun ν => u (p,ν)) θ v

/-- The optical map on the slice at time r. -/
def Φ (_h : Y) (r : J) (θ : Sphere) (z : P r) : Target θ :=
  WithLp.toLp 2 (u (j r z,θ),angularGradient (fun ν => u (j r z,ν)) θ)

theorem Φ_norm (r : J) (θ : Sphere) (z : P r) :
    ‖h.Φ r θ z‖^2 = ‖u (j r z,θ)‖^2 + ‖angularD (fun ν => u (j r z,ν)) θ‖^2 := by
  rw [← angularGradient_norm]
  exact WithLp.prod_norm_sq_eq_of_L2 (h.Φ r θ z)

/-- In an orthonormal basis of the tangent plane the coordinates of the optical
map are u and its two angular derivatives. -/
theorem Φ_coordinates (r : J) (θ : Sphere) (z : P r)
    (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (i : Fin 2) :
    (h.Φ r θ z).fst = u (j r z,θ) ∧ e.repr (h.Φ r θ z).snd i = h.label θ (e i) (j r z) := by
  refine ⟨rfl,?_⟩
  rw [e.repr_apply_apply,real_inner_comm]
  exact angularGradient_pair _ _ _

/-- Condition (D2) at one point and angle. -/
def D2At (ε : ℝ) (p : M) (θ : Sphere) : Prop := |h.b p θ - 1| + ‖h.db p θ‖ ≤ ε

/-- Condition (D3) at one point and angle. -/
def D3At (ε : ℝ) (p : M) (θ : Sphere) : Prop :=
  ∀ v w : planeAt θ, |h.Gram p θ v w - ⟪v,w⟫| ≤ ε * ‖v‖ * ‖w‖

def D1 (K : Set ℝ) : Prop := ∀ p, t p ∈ K → h.n p ∈ Icc (1/2 : ℝ) 2

def D2 (K : Set ℝ) (ε : ℝ) : Prop := ∀ p, t p ∈ K → ∀ θ, h.D2At ε p θ

def D3 (K : Set ℝ) (ε : ℝ) : Prop := ∀ p, t p ∈ K → ∀ θ, h.D3At ε p θ

def D4 (K : Set ℝ) (ε : ℝ) : Prop := ∀ p, t p ∈ K → ∀ θ ν : Sphere,
  (1 - ε) * ‖θ.val - ν.val‖ ≤ vectorLength g (h.N p θ - h.N p ν) ∧
    vectorLength g (h.N p θ - h.N p ν) ≤ (1 + ε) * ‖θ.val - ν.val‖

/-- The optical map at each time in K and each angle is a diffeomorphism onto the
entire target. -/
def D5 (K : Set ℝ) : Prop := ∀ r : J, r.val ∈ K → ∀ θ,
  ∃ e : P r ≃ₘ^∞⟮𝓘(ℝ,V),𝓘(ℝ,Target θ)⟯ Target θ, ⇑e = h.Φ r θ

/-- The dispersive hypotheses with constant ε on the part of the slab over the
interval K, (S4). -/
structure Hypotheses (K : Set ℝ) (ε : ℝ) : Prop where
  interval : K.OrdConnected
  subset : K ⊆ J.carrier
  pos : 0 < ε
  small : ε ≤ 1/20
  lapse : h.D1 K
  phase : h.D2 K ε
  gram : h.D3 K ε
  normals : h.D4 K ε
  charts : h.D5 K

variable {h} {K K' : Set ℝ} {ε ε' : ℝ}

theorem D1.mono (H : h.D1 K) (hs : K' ⊆ K) : h.D1 K' := fun p hp => H p (hs hp)

theorem D2.mono (H : h.D2 K ε) (hs : K' ⊆ K) (he : ε ≤ ε') : h.D2 K' ε' :=
  fun p hp θ => (H p (hs hp) θ).trans he

theorem D3.mono (H : h.D3 K ε) (hs : K' ⊆ K) (he : ε ≤ ε') : h.D3 K' ε' :=
  fun p hp θ v w => (H p (hs hp) θ v w).trans (by gcongr)

theorem D4.mono (H : h.D4 K ε) (hs : K' ⊆ K) (he : ε ≤ ε') : h.D4 K' ε' :=
  fun p hp θ ν => ⟨le_trans (by gcongr) (H p (hs hp) θ ν).1,
    (H p (hs hp) θ ν).2.trans (by gcongr)⟩

theorem D5.mono (H : h.D5 K) (hs : K' ⊆ K) : h.D5 K' := fun r hr => H r (hs hr)

theorem Hypotheses.mono (H : h.Hypotheses K ε) (hc : K'.OrdConnected) (hs : K' ⊆ K)
    (he : ε ≤ ε') (hu : ε' ≤ 1/20) : h.Hypotheses K' ε' :=
  ⟨hc,hs.trans H.subset,H.pos.trans_le he,hu,H.lapse.mono hs,H.phase.mono hs he,
    H.gram.mono hs he,H.normals.mono hs he,H.charts.mono hs⟩

variable (h)

/-- All five conditions are vacuous on the empty interval, for every ε. -/
theorem vacuous (ε : ℝ) : h.D1 ∅ ∧ h.D2 ∅ ε ∧ h.D3 ∅ ε ∧ h.D4 ∅ ε ∧ h.D5 ∅ :=
  ⟨fun _ hp => hp.elim,fun _ hp => hp.elim,fun _ hp => hp.elim,fun _ hp => hp.elim,
    fun _ hr => hr.elim⟩

/-- On a singleton they are conditions on a single slice. -/
theorem singleton (r : J) (ε : ℝ) :
    (h.D1 {r.val} ↔ ∀ z, h.n (j r z) ∈ Icc (1/2 : ℝ) 2) ∧
    (h.D2 {r.val} ε ↔ ∀ z θ, h.D2At ε (j r z) θ) ∧
    (h.D3 {r.val} ε ↔ ∀ z θ, h.D3At ε (j r z) θ) ∧
    (h.D4 {r.val} ε ↔ ∀ z (θ ν : Sphere),
      (1 - ε) * ‖θ.val - ν.val‖ ≤ vectorLength g (h.N (j r z) θ - h.N (j r z) ν) ∧
        vectorLength g (h.N (j r z) θ - h.N (j r z) ν) ≤ (1 + ε) * ‖θ.val - ν.val‖) ∧
    (h.D5 {r.val} ↔ ∀ θ, ∃ e : P r ≃ₘ^∞⟮𝓘(ℝ,V),𝓘(ℝ,Target θ)⟯ Target θ, ⇑e = h.Φ r θ) := by
  have H (Q : M → Prop) : (∀ p, t p ∈ ({r.val} : Set ℝ) → Q p) ↔ ∀ z, Q (j r z) := by
    refine ⟨fun hq z => hq _ (h.level r z),fun hq p hp => ?_⟩
    have hp' : p ∈ range (j r) := (h.levels r).symm ▸ hp
    obtain ⟨z,rfl⟩ := hp'
    exact hq z
  refine ⟨H _,H _,H _,H _,fun hq θ => hq r rfl θ,?_⟩
  intro hq s hs
  obtain rfl : s = r := Subtype.ext hs
  exact hq

end PhaseFamily

end Curvature.Dispersive
