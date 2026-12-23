import Curvature.Strategy.Provisional.Data
import Curvature.Initial.SignedChart.Sign
import Curvature.Optical.InitialCap.Cauchy

/-!
# Provisional data of a cap input

Definition 152.2, `st:fm152-1:provisional-data`, second part. The provisional geometry starts from
the physical pair `(g_J(4x),4k_J(4x))` of a cutoff input and from the seed of its auxiliary pair,
and satisfies (B1), (B3), (B4) and the fixed face form of (B2) with the bound `m = Mε`. Every
shorter positive prefix is again a set of provisional data with the same sizes.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Bel (ChartSpace)
open Initial.Annulus (CutoffInput Parameters)
open Initial.SignedChart (argument)
open Optical
open Optical.InitialCap (reflected)
open Optical.Lapse (Framed slab)
open Optical.NormalData (Sign plus minus signed)
open RicciCoordinates (form)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S r d e m : ℝ}

namespace Geometry

/-- The initial data are the physical pair of the input and its seed. -/
structure Initial (G : Geometry S d) (P : Preparation p) (D : CutoffInput p)
    (hs : D.d.η.toReal ≤ P.threshold) : Prop where
  metric : ∀ x : ChartSpace, G.g (0,x) = form (D.h x)
  second : ∀ x u v : ChartSpace, G.k (0,x) u v = form (D.l x) u v
  incoming : ∀ (x : Space) (θ : Sphere), G.phases.u minus (0,x,θ) = P.U D hs (x,θ)
  outgoing : ∀ (x : Space) (θ : Sphere), G.phases.u plus (0,x,θ) = -P.U D hs (x,-θ)

/-- The bounds (B1), (B3), (B4), and (B2) on all levels and all restrictions `{r ≤ t ≤ S}`. -/
structure Bounds (G : Geometry S d) (m : ℝ) : Prop where
  b1 : G.mixed ⊤ 2 G.R ≤ ENNReal.ofReal m
  b2 : ∀ (σ : Sign) (θ : Sphere) (a : ℝ), ∀ r ∈ Ico 0 S,
    G.phases.flux σ θ a r ≤ ENNReal.ofReal m
  b3 : G.mixed ⊤ 2 G.pairs + G.mixed ⊤ 2 (G.full G.pairs) ≤ ENNReal.ofReal m
  b4 : G.mixed ⊤ 4 G.pairs₀ + G.mixed ⊤ 2 (G.d G.pairs₀) + G.mixed 2 ⊤ G.pairs₀ +
      G.mixed ⊤ 3 (G.d G.pairs₀) + G.mixed ⊤ (3/2) (G.d (G.d G.pairs₀)) +
      G.mixed 2 (42/13) (G.dt G.pairs₀) + G.mixed 2 (14/9) (G.d (G.dt G.pairs₀)) ≤
    ENNReal.ofReal m

variable {G : Geometry S d} {P : Preparation p} {D : CutoffInput p}
    {hs : D.d.η.toReal ≤ P.threshold}

/-- The bounds persist on shorter positive prefixes. -/
theorem Bounds.restrict (h : G.Bounds m) (hr : r ∈ Ioc 0 S) : (G.restrict hr).Bounds m := by
  have hA (i) : EqOn ((cut G.toFramed hr).pairs i) (G.pairs i) (slab r) :=
    fun z hz => cut_conn _ hr hz _ _ _
  have hT (i) : EqOn ((cut G.toFramed hr).pairs₀ i) (G.pairs₀ i) (slab r) :=
    fun z hz => cut_conn _ hr hz _ _ _
  have hd := cut_d G.toFramed hr G.pairs₀_smooth hT
  have ht := cut_dt G.toFramed hr G.pairs₀_smooth hT
  have sd := G.d_smooth G.pairs₀_smooth
  have st (i) : ContDiffOn ℝ ∞ (G.dt G.pairs₀ i) (slab S) :=
    ((G.pairs₀_smooth i).fderivWithin G.unique (by simp)).clm_apply G.T_smooth
  constructor
  · exact (cut_mixed _ hr (fun i z hz => cut_R _ hr hz i) _ _).trans h.b1
  · intro σ θ a ρ hρ
    exact (G.phases.cut_flux hr σ θ a ρ).trans (h.b2 σ θ a ρ ⟨hρ.1,hρ.2.trans_le hr.2⟩)
  · exact (add_le_add (cut_mixed _ hr hA _ _)
      (cut_mixed _ hr (cut_full _ hr G.pairs_smooth hA) _ _)).trans h.b3
  · refine le_trans ?_ h.b4
    gcongr
    · exact cut_mixed _ hr hT _ _
    · exact cut_mixed _ hr hd _ _
    · exact cut_mixed _ hr hT _ _
    · exact cut_mixed _ hr hd _ _
    · exact cut_mixed _ hr (cut_d _ hr sd hd) _ _
    · exact cut_mixed _ hr ht _ _
    · exact cut_mixed _ hr (cut_d _ hr st ht) _ _

theorem Initial.restrict (h : G.Initial P D hs) (hr : r ∈ Ioc 0 S) :
    (G.restrict hr).Initial P D hs where
  metric := h.metric
  second x u v := (cut_k _ hr ⟨⟨le_rfl,hr.1.le⟩,mem_univ _⟩ u v).trans (h.second x u v)
  incoming := h.incoming
  outgoing := h.outgoing

/-- The cap values of both phases are the ordered phases of the reflected seed. -/
theorem Initial.phases (h : G.Initial P D hs) (σ : Sign) (x : Space) (θ : Sphere) :
    G.phases.u σ (0,x,θ) = signed (reflected (P.U D hs)) σ (x,θ) := by
  rcases NormalData.signs σ with rfl | rfl
  · rw [(InitialCap.ordered_phases _).1]
    exact h.outgoing x θ
  · rw [(InitialCap.ordered_phases _).2]
    exact h.incoming x θ

/-- The functions `v_σ = σu_σ` start from `-U(x,-σω)`. -/
theorem Initial.v (h : G.Initial P D hs) (σ : Sign) (x : Space) (θ : Sphere) :
    G.transported.v σ (0,x) θ = -P.U D hs (x,-argument σ θ) := by
  rcases NormalData.signs σ with rfl | rfl
  · refine (one_mul _).trans ((h.outgoing x θ).trans ?_)
    rw [Initial.SignedChart.argument_plus]
  · refine (congrArg (-1 * ·) (h.incoming x θ)).trans ?_
    rw [Initial.SignedChart.argument_minus,neg_neg,neg_one_mul]

end Geometry

/-- **Definition** `st:fm152-1:provisional-data`. Provisional data over `[0,S]` for a cap input
of the preparation, with the sizes `(ε,M,η)` and the distortion bound `d`. -/
structure ProvisionalData (P : Preparation p) (D : CutoffInput p)
    (hs : D.d.η.toReal ≤ P.threshold) (S d : ℝ) (z : Sizes) extends Geometry S d where
  input : D.d.η.toReal ≤ z.η
  initial : toGeometry.Initial P D hs
  bounds : toGeometry.Bounds z.m

namespace ProvisionalData

variable {P : Preparation p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}
    (I : ProvisionalData P D hs S d z)

/-- The data on a shorter positive prefix, with unchanged sizes. -/
def restrict (hr : r ∈ Ioc 0 S) : ProvisionalData P D hs r d z where
  toGeometry := I.toGeometry.restrict hr
  input := I.input
  initial := I.initial.restrict hr
  bounds := I.bounds.restrict hr

/-- The data with a larger distortion bound. -/
def weaken (h : d ≤ e) : ProvisionalData P D hs S e z where
  toGeometry := I.toGeometry.weaken h
  input := I.input
  initial := ⟨I.initial.metric,I.initial.second,I.initial.incoming,I.initial.outgoing⟩
  bounds := ⟨I.bounds.b1,I.bounds.b2,I.bounds.b3,I.bounds.b4⟩

include I in
/-- The two sizes of the definition satisfy `max(ε_in,m) ≤ η ≤ 1`. -/
theorem sizes : max D.d.η.toReal z.m ≤ z.η ∧ z.η ≤ 1 := ⟨max_le I.input z.small,z.unit⟩

/-- The framed data of size `m` with the low bounds. -/
def normalData : Lapse.NormalData S z.m where
  toFramed := I.toFramed
  time := I.time
  size := z.m_mem.1
  vacuum := I.vacuum
  maximal := I.maximal
  coulomb := I.coulomb
  curvature := I.bounds.b1
  spatial := by
    refine le_trans (add_le_add le_rfl ?_) I.bounds.b3
    refine eLpNorm_mono_enorm fun t => eLpNorm_mono_real fun x => ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_succ (n := 3)]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  temporal := by
    refine le_trans ?_ I.bounds.b4
    simp only [add_assoc]
    exact add_le_add le_rfl le_self_add

end ProvisionalData
end Curvature.Strategy.Provisional
