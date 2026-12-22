import Curvature.Dispersive.Phase.Angular
import Curvature.TransportCap.Coarea
import Curvature.TransportCap.Cutoff
import Curvature.TransportCap.Fields
import Curvature.TransportCap.Products

/-!
# The slab, the caps and the bounds of the physical transport data

Definition `st:fm139-1:transport-data`. The geometric part is a maximal vacuum optical slab over
`ℝ³` in the normal coordinates, with the metric comparison and the charts transported by `n L`.
It contains its initial slice. A cap has a dyadic frequency, the chord bound of the normals and
`w = √Λ (N_ω - N_ν)`. The bounds (1), the split of the shear and the ray inputs (3) are separate
records, so that a lemma can use a part of them and several caps can share the geometry and the
split. The transport identities (2) hold on every such slab. The face bounds are taken in the
essential convention of the own norms, which follows from bounds on every face.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere ChartPlane σ)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Tensor (ComplexTensor)
open Dispersive (angularD)

section Length

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (D : NormalSlab J E M) {p : ℝ × M}

theorem slice_length_smul (r : ℝ) (v : E) : D.length p (r • v) = |r| * D.length p v := by
  have h : D.slice p (r • v) (r • v) = r ^ 2 * D.slice p v v := by
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  change √(D.slice p (r • v) (r • v)) = _
  rw [h,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs]
  rfl

variable [MeasurableSpace M] [MeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω] {B : Set Ω}
    {Y Z : ℝ × M → Ω → E}

omit [FiniteDimensional ℝ E] in
theorem BorelVector.change {Ω' : Type*} [MeasurableSpace Ω'] {B' : Set Ω'} {j : Ω' → Ω}
    (hY : BorelVector J B Y) (hj : Measurable j) (hB : MapsTo j B' B) :
    BorelVector J B' fun p ϑ => Y p (j ϑ) := by
  intro χ hχ
  let i (z : ↥((J.carrier ×ˢ χ.source) ×ˢ B')) : ↥((J.carrier ×ˢ χ.source) ×ˢ B) :=
    ⟨(z.val.1,j z.val.2),z.property.1,hB z.property.2⟩
  have hi : Measurable i := ((measurable_fst.comp measurable_subtype_coe).prodMk
    (hj.comp (measurable_snd.comp measurable_subtype_coe))).subtype_mk
  exact (hY χ hχ).comp hi

variable [BorelSpace E]

theorem BorelVector.increment (hY : BorelVector J B Y) (hZ : BorelVector J B Z) (r : ℝ) :
    BorelVector J B fun p θ => r • (Y p θ - Z p θ) := by
  haveI : SecondCountableTopology E := (finBasis ℝ E).equivFunL.toHomeomorph.secondCountableTopology
  intro χ hχ
  refine Eq.mp (congrArg Measurable (funext fun z => ?_)) (((hY χ hχ).sub (hZ χ hχ)).const_smul r)
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) χ z.val.1.2
  change r • (L (Y z.val.1 z.val.2) - L (Z z.val.1 z.val.2)) =
    L (r • (Y z.val.1 z.val.2 - Z z.val.1 z.val.2))
  rw [map_smul,map_sub]

end Length

/-- The geometric part of the physical transport data, a smooth maximal vacuum slab over `ℝ³` with
an increasing optical phase at every angle, `1/2 ≤ n ≤ 1`, `1/2 ≤ b ≤ 5/4`, a metric between
`K⁻¹` and `K` in the normal coordinates and in the labels `(s,y)`, and faces with onto charts
transported by `n L`. The time `0` belongs to the slab. -/
structure Transport (S K : ℝ) extends OpticalSlab S Space where
  height_le : S ≤ 1
  one_le : 1 ≤ K
  maximal : slab.Maximal
  vacuum : slab.Vacuum
  n_mem : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → slab.n p ∈ Icc (1/2 : ℝ) 1
  b_mem : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ, phase.b p θ ∈ Icc (1/2 : ℝ) (5/4)
  compared : Compared slab K
  chart : ∀ θ, RayChart slab (phase.phase θ) K

namespace Transport

variable {S K : ℝ} (G : Transport S K) {p : ℝ × Space} {θ : Sphere}

/-- The null lapse `b_ω`, with `T u_ω = b_ω⁻¹`. -/
def b (p : ℝ × Space) (θ : Sphere) : ℝ := G.phase.b p θ

/-- The unit normal `N_ω = -b_ω ∇u_ω`. -/
def N (p : ℝ × Space) (θ : Sphere) : Space := Optical.PhaseSlab.normal G.phase p θ

/-- The null generator `L_ω = T + N_ω`. -/
def L (p : ℝ × Space) (θ : Sphere) : ℝ × Space := G.phase.L p θ

/-- The null expansion `τ_ω = tr χ_ω`. -/
def tau (p : ℝ × Space) (θ : Sphere) : ℝ := Optical.PhaseSlab.tau G.phase p θ

/-- The coefficient `d_ω = k(N_ω,N_ω) - N_ω log n`. -/
def d (p : ℝ × Space) (θ : Sphere) : ℝ := (G.phase.jet p θ).d

/-- The null second form in the spatial slots, extended by zero on `N_ω`. -/
def chi (p : ℝ × Space) (θ : Sphere) : ComplexTensor Space 0 2 := chiSlots G.phase p θ

/-- The trace-free part `χ_ω - τ_ω g_P/2` in the spatial slots. -/
def hat (p : ℝ × Space) (θ : Sphere) : ComplexTensor Space 0 2 := hatSlots G.phase p θ

/-- The length of a spatial tensor for the slice metric. -/
def size {r s : ℕ} (p : ℝ × Space) (T : ComplexTensor Space r s) : ℝ := tensorLength G.slab p T

/-- The derivative along the null generator. -/
def along (f : ℝ × Space → ℝ) (p : ℝ × Space) (θ : Sphere) : ℝ :=
  diff (Time.Domain.closedInterval G.pos) f p (G.L p θ)

/-- The family of phases as geometric data for the caps. -/
def family : Family S Space Space := .ofOptical G.toOpticalSlab G.height_le G.n_mem G.b_mem

/-- The spacetime volume. -/
def V : Measure (ℝ × Space) := slabVolume G.slab

/-- The increasing branch has `T u_ω = b_ω⁻¹`. -/
theorem rate_lapse (p : ℝ × Space) (θ : Sphere) :
    G.slab.rate p (G.phase.phase θ) = (G.b p θ)⁻¹ := (inv_inv _).symm

/-- The charts of the faces are transported by `n L`, since their spatial velocity is `n N`. -/
theorem direction_eq (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    direction G.slab (G.phase.phase θ) p = G.N p θ :=
  congrArg (fun r : ℝ => -(r • G.phase.gradU p θ)) (lapse_phase G.phase hp (mem_univ θ))

theorem b_pos (hp : p.1 ∈ Icc 0 S) (θ : Sphere) : 0 < G.b p θ :=
  lt_of_lt_of_le (by norm_num) (G.b_mem p hp θ).1

/-- At every angle the phase is regular on the slab. -/
theorem regular (θ : Sphere) : Regular G.slab (G.phase.phase θ) := G.family.regular θ

/-- The transport identities (2) of the definition. -/
theorem identities (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    G.along (fun q => G.b q θ) p θ = -(G.b p θ * G.d p θ) ∧
      G.along (fun q => G.tau q θ) p θ =
        -(G.tau p θ ^ 2 / 2) - G.size p (G.hat p θ) ^ 2 - G.d p θ * G.tau p θ :=
  ⟨lapse_transport (P := G.phase) hp (mem_univ θ),
    expansion_transport G.phase hp (mem_univ θ) G.vacuum⟩

/-- `|χ|² = |χ̂|² + τ²/2`. -/
theorem size_chi (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    G.size p (G.chi p θ) ^ 2 = G.size p (G.hat p θ) ^ 2 + G.tau p θ ^ 2 / 2 :=
  chi_square G.phase hp (mem_univ θ)

/-- The phase at a fixed angle has the null lapse as inverse length of its gradient. -/
theorem lapse_eq (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    lapse G.slab (G.phase.phase θ) p = G.b p θ := lapse_phase G.phase hp (mem_univ θ)

end Transport

/-- A cap over a transport slab with the frequency `Λ = 2^j` and the chord bound of the normals. -/
structure Cap {S K : ℝ} (G : Transport S K) extends Datum where
  j : ℕ
  dyadic : Λ = 2 ^ j
  chord : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ toDatum.cap,
    G.slab.length p (G.N p θ - G.N p ν) ≤ K * ‖θ.val - ν.val‖

namespace Cap

variable {S K : ℝ} {G : Transport S K} (c : Cap G) {p : ℝ × Space} {θ : Sphere}

theorem center_mem : c.ν ∈ c.cap := Metric.mem_closedBall_self c.δ_pos.le

theorem mem_cap : θ ∈ c.cap ↔ ‖θ.val - c.ν.val‖ ≤ c.δ := by
  rw [Datum.cap,Metric.mem_closedBall,Subtype.dist_eq,dist_eq_norm]

/-- The spatial vector `w_ω = √Λ (N_ω - N_ν)`. -/
def w (p : ℝ × Space) (θ : Sphere) : Space := √c.Λ • (G.N p θ - G.N p c.ν)

/-- The cap data of the physical fields, with `|w| ≤ K c_*`. -/
def capData : CapData S Space Space where
  toFamily := G.family
  toDatum := c.toDatum
  K := K
  one_le_K := G.one_le
  w := c.w
  borel_w := by
    have h := borel_normal G.phase
    exact BorelVector.increment (h.change measurable_id fun _ _ => mem_univ _)
      (h.change (j := fun _ => c.ν) measurable_const fun _ _ => mem_univ _) (√c.Λ)
  bound_w p hp θ hθ := by
    have hs : 0 < √c.Λ := Real.sqrt_pos.mpr c.Λ_pos
    have h1 : √c.Λ * c.δ = c.c := mul_div_cancel₀ _ hs.ne'
    change G.slab.length p (√c.Λ • (G.N p θ - G.N p c.ν)) ≤ K * c.c
    rw [slice_length_smul,abs_of_pos hs]
    calc √c.Λ * G.slab.length p (G.N p θ - G.N p c.ν) ≤ √c.Λ * (K * c.δ) :=
          mul_le_mul_of_nonneg_left ((c.chord p hp θ hθ).trans (mul_le_mul_of_nonneg_left
            (c.mem_cap.mp hθ) (zero_le_one.trans G.one_le))) hs.le
      _ = K * (√c.Λ * c.δ) := by ring
      _ = K * c.c := by rw [h1]

/-- The own norm of a field on the cap. -/
def own {W : Type*} [NormedAddCommGroup W] (q : ℝ≥0∞) (H : ℝ × Space → Sphere → W) : ℝ≥0∞ :=
  TransportCap.own G.family.face c.cap q H

/-- The norm `Q_ν` in the centre chart. -/
def Q {W : Type*} [NormedAddCommGroup W] (H : ℝ × Space → W) : ℝ≥0∞ := (G.chart c.ν).Q H

/-- The norm `𝓡_ν` in the centre chart. -/
def R {W : Type*} [NormedAddCommGroup W] (H : ℝ × Space → W) : ℝ≥0∞ := (G.chart c.ν).R H

/-- The norm `L²_z L¹_t` in the centre chart. -/
def one {W : Type*} [NormedAddCommGroup W] (H : ℝ × Space → W) : ℝ≥0∞ := (G.chart c.ν).one H

/-- The absolute cap `𝔄_ν^k[F]` of a real scalar symbol. -/
def absolute (a : ℤ) (k : ℕ) (F : ℝ × Space → Sphere → ℝ) (p : ℝ × Space) : ℝ≥0∞ :=
  ∫⁻ θ in c.cap, ENNReal.ofReal (c.η θ) * ENNReal.ofReal (G.slab.length p (c.w p θ)) ^ k *
    ‖F p θ‖ₑ * ‖c.F a θ (G.phase.phase θ p)‖ₑ ∂σ

/-- The cap `A_ν^k[F]` of a real scalar symbol in an orthonormal frame of the slices. It has `k`
spatial vector slots and complex coefficients. -/
def signed (e : SliceFrame G.slab) (a : ℤ) (k : ℕ) (F : ℝ × Space → Sphere → ℝ)
    (p : ℝ × Space) : PiLp 2 fun _ : Fin k → Fin 3 => ℂ :=
  (c.capData.operator e).signed a k (fun p θ => (F p θ : ℂ)) p

/-- The bounds (1), with `|b - 1| ≤ κ/2` for `κ = 1/64`. The parameter `ε` is the size, denoted
`η` in the text. -/
structure FirstOrder (ε : ℝ) : Prop where
  near : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ, |G.b p θ - 1| ≤ 1 / 64 / 2
  own_chi : c.own 2 (fun p θ => G.size p (G.chi p θ)) ≤ ENNReal.ofReal (K * ε)
  own_d : c.own 2 G.d ≤ ENNReal.ofReal (K * ε)
  trace : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, |G.tau p θ| ≤ K * ε
  centre : c.Q (fun p => G.size p (G.chi p c.ν)) + c.Q (fun p => G.d p c.ν) ≤
    ENNReal.ofReal (K * ε)
  slope : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ, ‖angularD (G.b p) θ‖ ≤ K * ε
  increment : c.own 2 (fun p θ => G.size p (G.chi p θ - G.chi p c.ν)) +
    c.own 2 (fun p θ => G.d p θ - G.d p c.ν) ≤ ENNReal.ofReal (K * ε * c.δ)

/-- The split `χ̂ = X + Y` into Borel real spatial two-tensors on the cap, with its bounds and the
own sixth norm of `χ`. -/
structure Split (ε Ksh : ℝ) (X Y : ℝ × Space → Sphere → Tensor Space 0 2) : Prop where
  borel_X : BorelTensor (Time.Domain.closedInterval G.pos) c.cap fun p θ => (X p θ,0)
  borel_Y : BorelTensor (Time.Domain.closedInterval G.pos) c.cap fun p θ => (Y p θ,0)
  sum : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, G.hat p θ = (X p θ + Y p θ,0)
  small : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, G.size p (X p θ,0) ≤ Ksh * ε
  own_chi : c.own 6 (fun p θ => G.size p (G.chi p θ)) ≤ ENNReal.ofReal (Ksh * ε)
  centre : eLpNorm (fun p => G.size p (Y p c.ν,0)) 6 G.V ≤ ENNReal.ofReal (Ksh * ε)
  increment : ∀ θ ∈ c.cap, ∀ q ∈ ({4,6} : Set ℝ≥0∞),
    eLpNorm (fun p => G.size p (Y p θ - Y p c.ν,0)) q G.V ≤ ENNReal.ofReal (Ksh * ε * c.δ)

end Cap

/-- A smooth cutoff in the normal labels, `0 ≤ χ₀ ≤ 1`, with the Euclidean bound `K_sh` of its
derivative, and a size `0 < ε ≤ κ = 1/64`. -/
structure Localizer (Ksh : ℝ) where
  ε : ℝ
  pos : 0 < ε
  le : ε ≤ 1 / 64
  one_le : 1 ≤ Ksh
  χ₀ : Space → ℝ
  smooth : ContDiff ℝ ∞ χ₀
  range : ∀ x, χ₀ x ∈ Icc (0:ℝ) 1
  slope : ∀ x, ‖fderiv ℝ χ₀ x‖ ≤ Ksh

namespace Transport

variable {S K : ℝ} (G : Transport S K)

/-- The symbol `f = χ₀ τ β^p` with `β = b - 1`. -/
def symbol {Ksh : ℝ} (m : Localizer Ksh) (r : ℕ) (p : ℝ × Space) (θ : Sphere) : ℝ :=
  m.χ₀ p.2 * G.tau p θ * (G.b p θ - 1) ^ r

end Transport

/-- The numerical factor `D_k⁰ = C₀ (A₀ c_*)^k (1+k)⁴`. -/
def rank (A C c : ℝ) (k : ℕ) : ℝ := C * (A * c) ^ k * (1 + k) ^ 4

namespace Cap

variable {S K Ksh : ℝ} {G : Transport S K} (c : Cap G)

/-- The ray inputs (3), with constants `A₀, C₀ ≥ 1` fixed before the rank. -/
structure RayInput (m : Localizer Ksh) (A₀ C₀ : ℝ) : Prop where
  one_A : 1 ≤ A₀
  one_C : 1 ≤ C₀
  bare : ∀ e, ∀ a ∈ Icc (-2:ℤ) 1, ∀ k,
    c.R (c.signed e a k fun _ _ => 1) ≤ ENNReal.ofReal (rank A₀ C₀ c.c k * c.γ)
  trace : ∀ e, ∀ a ∈ Icc (-2:ℤ) 1, ∀ k,
    c.R (c.signed e a k fun p θ => m.χ₀ p.2 * G.tau p θ) ≤
      ENNReal.ofReal (rank A₀ C₀ c.c k * m.ε * c.γ)
  strong : ∀ e, ∀ a ∈ Icc (-2:ℤ) 1, ∀ k r,
    c.R (c.signed e a k (G.symbol m r)) ≤
      ENNReal.ofReal (rank A₀ C₀ c.c k * (m.ε * (1 / 64) ^ r) * c.γ)
  bulk : ∀ e, ∀ a ∈ Icc (-2:ℤ) 1, ∀ k r, ∀ v ∈ Icc (-4:ℤ) 3,
    eLpNorm (c.signed e a k fun p θ => G.b p θ ^ v * G.symbol m r p θ) 2 G.V ≤
      ENNReal.ofReal (rank A₀ C₀ c.c k * (m.ε * (1 / 64) ^ r) * c.γ)

/-- The bounds of Definition `st:fm139-1:transport-data` on a cap of a transport slab. The size,
the cutoff, the split and all constants are parameters. -/
structure Physical (m : Localizer Ksh) (X Y : ℝ × Space → Sphere → Tensor Space 0 2)
    (A₀ C₀ : ℝ) : Prop where
  first : c.FirstOrder m.ε
  split : c.Split m.ε Ksh X Y
  rays : c.RayInput m A₀ C₀

end Cap

end Curvature.TransportCap
