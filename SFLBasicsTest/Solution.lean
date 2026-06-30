-- This file is adapted from https://github.com/plclub/sf-in-lean which is distributed under the Apache license 2.0: https://github.com/plclub/sf-in-lean/blob/main/LICENSE

import AutograderLib

-- # Basics: Functional Programming in Lean

-- The *functional style* of programming is founded on simple, everyday
-- mathematical intuitions: If a program has no side effects, then -- ignoring
-- efficiency -- all we need to understand about it is how it maps inputs to
-- outputs. That is, we can think of it as just a concrete method for
-- computing a mathematical function. This direct connection between programs
-- and simple mathematical objects supports both formal correctness proofs and
-- sound informal reasoning about program behavior. This is one sense of the
-- word "functional" in "functional programming."

-- The other sense in which functional programming is "functional" is that it
-- emphasizes the use of functions as *first-class* values -- i.e., values
-- that can be passed as arguments to other functions, returned as results,
-- included in data structures, etc. The recognition that functions can be
-- treated as data gives rise to a host of useful and powerful programming
-- idioms.

-- Other common features of functional languages include *algebraic data
-- types* and *pattern matching*, which make it easy to construct and
-- manipulate rich data structures, and *polymorphic types* supporting
-- abstraction and code reuse. Lean offers all of these features.

-- The first half of this chapter introduces some key elements of Lean's
-- functional programming language. The second half introduces some basic
-- *tactics* that can be used to prove properties of programs.

-- ## Data and Functions

-- ### Enumerated Types

-- One notable thing about Lean is that its set of built-in features is
-- *extremely* small. For example, instead of the usual palette of atomic data
-- types (booleans, integers, strings, etc.), Lean offers a powerful mechanism
-- for defining new data types from scratch, with all these familiar types as
-- instances.

-- Naturally, Lean also comes with an extensive standard library providing
-- definitions of booleans, numbers, and many common data structures like
-- lists and hash tables. But there is nothing magic or primitive about these
-- library definitions. To illustrate this fact, we will explicitly
-- recapitulate most of the definitions we need in this course, rather than
-- just referring to the standard library. However, we will take care to
-- harmonize those definitions with the ones in the standard library, so that,
-- by the time you are finished the course, you will have a good grasp of how
-- the standard library is organized.

-- ### Days of the Week

-- To see how the datatype definition mechanism works, let's start with a very
-- simple example. The following declaration tells Lean that we are defining a
-- set of data values -- a *type*.

inductive Day : Type where
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday
  | sunday

-- The new type is called `Day`, and its members are `monday`, `tuesday`, etc.
-- These members are also called the *constructors* of the `Day` type, since
-- they can be use to construct elements of that type.

-- Having defined `Day`, we can write Lean functions that operate on days.

def nextWorkingDay (d : Day) : Day :=
  match d with
  | Day.monday    => Day.tuesday
  | Day.tuesday   => Day.wednesday
  | Day.wednesday => Day.thursday
  | Day.thursday  => Day.friday
  | Day.friday    => Day.monday
  | Day.saturday  => Day.monday
  | Day.sunday    => Day.monday

-- Note that the argument and return types of this function are explicitly
-- declared on the first line. Like most functional programming languages,
-- Lean can often figure out these types for itself when they are not given
-- explicitly -- i.e., it can do *type inference* -- but we'll generally
-- include them to make reading easier.

-- The `match` keyword is Lean's keyword for *pattern matching*: the
-- functional programming way of examining and making decisions on data. When
-- evaluating `match d with...`, Lean will examine the structure of `d` to see
-- which case to execute; if `d` is `Day.monday`, for example, it will
-- evaluate the first case of the `match` statement; if `d` is `Day.friday` it
-- will evaluate the fifth case. (There is much more to say about pattern
-- matching -- we'll introduce more of its features as the need arises.)

-- You may notice that we qualified all the constructors before using them,
-- writing `Day.monday` instead of just `monday`, for example. You may wonder
-- if this is necessary.

-- Lean places all constructors into a "namespace" associated with their type,
-- and requires uses of those constructors to be prefixed with their
-- namespace. We will see in a little bit how to enter a namespace and avoid
-- this requirement, but for now, if we wish to be a bit more concise, we can
-- use a syntax with just a `.`, like `.monday`, that lets us know we're
-- qualifying a name without having to type too much. A more concise (but
-- equivalent) definition of `nextWorkingDay` is given below.

def nextWorkingDay' (d : Day) : Day :=
  match d with
  | .monday    => .tuesday
  | .tuesday   => .wednesday
  | .wednesday => .thursday
  | .thursday  => .friday
  | .friday    => .monday
  | .saturday  => .monday
  | .sunday    => .monday

-- When full qualification is not necessary to disambiguate, we will prefer
-- the shorter syntax with just the `.`.

-- Having defined a function, we should check that it works on some examples.
-- There are a few different ways to do this in Lean. One is to use the
-- `#eval` command to evaluate a compound expression involving
-- `nextWorkingDay`. (Lean's responses are shown in comments.)

#eval nextWorkingDay .friday

#eval nextWorkingDay (nextWorkingDay .saturday)

-- (We show Lean's responses in comments; if you have a computer handy, this
-- would be an excellent moment to fire up VS Code with the Lean extension and
-- try it for yourself. Load this file, `Basics.lean`, from the book's Lean
-- sources, find the above example, and observe the result in the Lean
-- InfoView panel.)

-- ### Aside: Using the VS Code Lean Extension

-- In VS Code, development of Lean code is supported by the Lean Extension,
-- which provides an interactive "InfoView" panel that displays the results of
-- commands like `#eval` and `#check`, as well as the current goal state when
-- working on proofs. You can hover over expressions in the source code to see
-- their types, and you can click on the results in the InfoView to navigate
-- to their definitions. This makes it easier to understand how your code is
-- being interpreted by Lean and to debug any issues that arise.

-- The InfoView always follows your cursor, and Lean typechecks the file as
-- you edit it, so you can see the results of your changes immediately. You
-- can also use the InfoView to explore the definitions of functions and types
-- that you're using, which can be very helpful for understanding how they
-- work.

-- If you haven't already, install the Lean Extension in VS Code and open the
-- `Basics.lean` file to see the InfoView in action. Try hovering over the
-- `nextWorkingDay` function and the `Day` type to see their definitions, and
-- experiment with adding your own `#eval` commands to test other inputs.

-- For `#eval` and other commands, we show Lean's responses in comments; if
-- you hover over the `#eval` commands above, you will see the popup that
-- contains the output should match what's in the comment below. Experiment
-- with adding your own `#eval` commands to test other inputs.

-- Continuing with our simple type and function, we can record what we
-- *expect* the result of calling a function to be in the form of a Lean
-- `example`:

example : nextWorkingDay (nextWorkingDay .saturday) = .tuesday := by
  rfl

-- This declaration asserts that the second working day after `saturday` is
-- `tuesday`. Having made the assertion, we can also ask Lean to *verify* it.
-- The `by rfl` can be read as "The assertion we've just made can be proved by
-- observing that both sides of the equality evaluate to the same thing."

-- `rfl` stands for "reflexivity," which is the principle that any value is
-- equal to itself. After evaluation, both sides of the equality are the same
-- value, so the assertion is true by reflexivity. If we had made a different
-- assertion, such as
-- `example : nextWorkingDay (nextWorkingDay .saturday) =
-- .monday`, then Lean
-- would not be able to verify it and would instead signal an error. Try it
-- out!

-- We can also ask Lean to *compile* our definitions to efficient native code.

-- Lean compiles to C, which is then compiled to machine code by a standard C
-- compiler. This facility is very useful, since it gives us a path from
-- proved-correct algorithms written in Lean to efficient executables. We'll
-- come back to this topic in later chapters.

-- ### Booleans

-- Following the pattern of the days of the week above, we can define the
-- standard type `Bool` of booleans, with members `true` and `false`.

-- We define our own `MyBool` to teach the concept of building from scratch;
-- later we'll switch to Lean's built-in `Bool`. We use a different name to
-- make explicit that this is not the same type as Lean's built-in, but their
-- definitions are equivalent.

inductive MyBool : Type where
  | true
  | false

-- The next command opens a new namespace so that our definitions don't clash
-- with ones from the standard library. We'll discuss it in more detail below.

namespace MyBool

-- Functions over booleans can be defined in the same way as above

def notb (b : MyBool) : MyBool :=
  match b with
  | .true =>  .false
  | .false => .true

def andb (b1 : MyBool) (b2 : MyBool) : MyBool :=
  match b1 with
  | .true => b2
  | .false => .false

def orb (b1 : MyBool) (b2 : MyBool) : MyBool :=
  match b1 with
  | .true => .true
  | .false => b2

-- The last two definitions illustrate Lean's syntax for multi-argument
-- functions. The corresponding multi-argument *application* syntax is
-- illustrated by the following tests, which effectively constitute a complete
-- specification -- a truth table -- for the `orb` function:

example : orb .true  .false = .true  := by rfl
example : orb .false .false = .false := by rfl
example : orb .false .true  = .true  := by rfl
example : orb .true  .true  = .true  := by rfl

-- We can define new symbolic notations for existing definitions. Because Lean
-- already defines the same notations for the built-in `Bool`, we restrict
-- ours locally to a *section*. Don't worry for now about how the notation is
-- defined.

section
local prefix:40 (priority := high) "!" => notb
local infixl:35 (priority := high) " && " => andb
local infixl:30 (priority := high) " || " => orb

example : (.false || .false || .true) = .true := by rfl

example : (!.false) = .true := by rfl
end

-- ### Exercise (1 star): nandb ⭐

-- The `sorry` keyword is a placeholder for an incomplete proof or definition.
-- We use it in exercises to indicate the parts that we're leaving for you --
-- i.e., your job is to replace `sorry` with real definitions and proofs.

-- Remove `sorry` below and complete the definition of the following function.
-- The function should return `.true` if either or both of its inputs are
-- `.false`. Make sure that the `example` assertions below can be verified by
-- Lean.

@[autogradedDef 1.0]
def nandb (b1 : MyBool) (b2 : MyBool) : MyBool
  := (match b1 with
  | .true => notb b2
  | .false => .true)

@[autogradedProof 1.0]
theorem nandb_test1 : nandb .true  .false  = .true  := (by rfl)
theorem nandb_test2 : nandb .false .false =  .true  := (by rfl)
theorem nandb_test3 : nandb .false .true  =  .true  := (by rfl)
theorem nandb_test4 : nandb .true  .true   = .false := (by rfl)

-- ### Exercise (1 star): andb3 ⭐

-- Do the same for the `andb3` function below. This function should return
-- `true` when all of its inputs are `true`, and `false` otherwise.

@[autogradedDef 1.0]
def andb3 (b1 : MyBool) (b2 : MyBool) (b3 : MyBool) : MyBool
  := (andb b1 (andb b2 b3))

@[autogradedProof 1.0]
theorem andb3_test1 : andb3 .true .true .true  = .true  := (by rfl)
theorem andb3_test2 : andb3 .false .true .true = .false := (by rfl)
theorem andb3_test3 : andb3 .true .false .true = .false := (by rfl)
theorem andb3_test4 : andb3 .true .true .false = .false := (by rfl)

-- Now that we've seen how to define our own booleans, let's switch to Lean's
-- built-in `Bool` type, which has the same structure but comes with a lot of
-- useful functions and lemmas.

end MyBool

-- ### Types

-- Every expression in Lean has a type describing what sort of thing it
-- computes. The `#check` command asks Lean to print the type of an
-- expression.

#check true

-- If the thing after `#check` is followed by a colon and a type, Lean will
-- verify that the type of the expression matches the given type and signal an
-- error if not.

#check (true : Bool)
#check (not true : Bool)

-- Functions like `not` are themselves data values, just like `true` and
-- `false`. Their types are called *function types*, and they are written with
-- arrows.

#check not

-- The type of `not`, written `Bool → Bool` and pronounced "`Bool` arrow
-- `Bool`," can be read, "Given an input of type `Bool`, this function
-- produces an output of type `Bool`." Similarly, the type of `and`, written
-- `Bool → Bool → Bool`, can be read, "Given two inputs, each of type `Bool`,
-- this function produces an output of type `Bool`."

-- #### Aside: Unicode in Lean

-- Note that → is a unicode symbol, not a simple ASCII character. The Lean
-- Extension for VS Code provides convenient shortcuts for entering such
-- symbols. Simply type `\` (backslash) followed by the name of the symbol,
-- and the extension will automatically replace it with the actual symbol. For
-- example, typing `\->` or `\to` will produce →, and `\lambda` will produce
-- λ. To find out what backslash sequence produces a unicode symbol that you
-- can see on the screen, just hover over it.

-- ### New Types from Old

-- The types we have defined so far are simple examples of "enumerated types":
-- their definitions explicitly enumerate a finite set of elements, called
-- *constructors*. Here is a more interesting type definition, `Color`, where
-- one of the constructors takes an argument:

inductive RGB : Type where
  | red
  | green
  | blue

inductive Color : Type where
  | black
  | white
  | primary (p : RGB)

-- An `inductive` definition does two things:

-- - It introduces a set of new *constructors*. E.g., `RGB.red`,
--   `Color.primary`, `true`, `false`, `Day.monday`, etc. are constructors.

-- - It groups them into a new named type, like `Bool`, `RGB`, or `Color`.

-- *Constructor expressions* are formed by applying a constructor to zero or
-- more other constructors or constructor expressions, obeying the declared
-- number and types of the constructor arguments. E.g., these are valid
-- constructor expressions...

-- - `RGB.red`
-- - `true`
-- - `Color.primary` `RGB.red`

-- ...but these are not:

-- - `RGB.red` `Color.primary`
-- - `true` `RGB.red`
-- - `Color.primary` `(.primary .red)`

-- We can define functions on colors using pattern matching, just as we did
-- for `Day` and `Bool`.

def monochrome (c : Color) : Bool :=
  match c with
  | .black => true
  | .white => true
  | .primary p => false

-- Since the `primary` constructor takes an argument, a pattern that matches
-- `.primary` should include either a variable, a constant of appropriate
-- type, or `_`. Lean's convention is to use a `_` (called a *wildcard*) when
-- the argument to a constructor doesn't matter. In the definition of
-- `monochrome`, we don't use the argument to `.primary`, so a more idiomatic
-- definition would be:

def monochrome' (c : Color) : Bool :=
  match c with
  | .black => true
  | .white => true
  | .primary _ => false

-- We can use a constant argument to `.primary` to match a specific primary
-- color:

def isRed (c : Color) : Bool :=
  match c with
  | .black => false
  | .white => false
  | .primary .red => true
  | .primary _ => false

-- The pattern `.primary .red` will match only when `c` is `.primary` with the
-- argument `.red`. Patterns are checked in order, so the subsequent pattern
-- `.primary _` here means "the constructor `primary` applied to any `RGB`
-- constructor except `red`."

-- An alternative way to write the same function would be to explicitly nest
-- match statements:

def isRed' (c : Color) : Bool :=
  match c with
  | .black => false
  | .white => false
  | .primary r =>
    match r with
    | .red => true
    | _ => false

-- This function produces the same result as the old `isRed` but illustrates
-- the use of a pattern matching variable: the `.primary r` pattern stores the
-- `RGB` argument into variable `r`, and then pattern matches on that argument
-- to produce the final result.

-- ### Namespaces and Sections

-- Lean provides a *namespace system* to aid in organizing large developments.
-- If we enclose a collection of declarations in `namespace X ... end X`,
-- then, in the rest of the file after the `end`, these definitions will be
-- referred to by names like `X.foo` instead of just `foo`. In this book, we
-- will use this feature to limit the scope of definitions so that we are free
-- to reuse names from the standard library so we can redefine them and learn
-- about how they work. In large Lean developments, namespaces are used to
-- organize definitions and theorems the same way modules are used in other
-- programming languages.

def myFoo : Bool := true
namespace Playground
def myFoo : RGB := RGB.blue
end Playground

#check myFoo             -- Bool
#check Playground.myFoo  -- RGB

-- When inside a `namespace` region, definitions from the same namespace can
-- be referenced without prefixes. When a `namespace` shares the same name as
-- a type, definitions on that type are available inside the `namespace`
-- without a prefix. In the example below, we can use the `blue` constructor
-- without a `.` because we are inside the `RGB` `namespace`, which is the
-- same as `blue`'s type.

namespace RGB
def myBlue : RGB := blue
end RGB

-- Top-level definitions can also be prefixed by a namespace to put them in
-- the namespace "from the outside," without having to open and close it.

--- this works, because the definnition is qualified by `RGB.`
def RGB.myOtherBlue : RGB := myBlue

#check RGB.myBlue      -- RGB
#check RGB.myOtherBlue -- RGB

-- #check myBlue -- unknown identifier

-- When we do this, definitions inside that namespace are available without
-- qualification. So, for example, we could write the definition of
-- `nextWorkingDay''` earlier inside the `Day` namespace like so:

def Day.nextWorkingDay'' (d : Day) : Day :=
  match d with
  | monday    => tuesday
  | tuesday   => wednesday
  | wednesday => thursday
  | thursday  => friday
  | friday    => monday
  | saturday  => monday
  | sunday    => monday

-- We can also use `open` to bring the definitions of a namespace into the
-- current scope; after that, we can refer to any of the namespace's
-- definitions without a prefix.

namespace MyNamespace
def myDef : Bool := true
end MyNamespace

open MyNamespace

#check myDef -- Bool

-- ### Constructors with Multiple Parameters

namespace Playground

-- A single constructor with multiple parameters can be used to create a tuple
-- type. As an example, consider representing the four bits in a nibble (half
-- a byte). We first define a datatype `Bit` that resembles `Bool` (using the
-- constructors `b1` and `b0` for the two possible bit values) and then define
-- the datatype `Nibble`, which is a tuple of four bits.

inductive Bit : Type where
  | b1
  | b0

inductive Nibble : Type where
  | bits (x0 x1 x2 x3 : Bit)

#check (.bits .b1 .b0 .b1 .b0 : Nibble)

-- Note: The `bits` constructor illustrates a feature of multi-parameter
-- declarations, both for constructors and for functions: Instead of writing
-- `(x0 : Bit) (x1 : Bit) ...` we write `(x0 x1 ... : Bit)` since all of the
-- variables have the same type. We could have done the same with the function
-- definition `orb` above, writing `orb (b1 b2 : MyBool)` rather than
-- `orb (b1 : MyBool) (b2 : MyBool)`.

-- The `bits` constructor acts as a wrapper for its contents. Unwrapping is
-- done by pattern matching, as in the `allZero` function below, which tests a
-- Nibble to see if all its bits are `b0`.

def allZero (nb : Nibble) : Bool :=
  match nb with
  | .bits .b0 .b0 .b0 .b0 => true
  | .bits _   _   _   _   => false

example : allZero (.bits .b1 .b0 .b1 .b0) = false := by rfl
example : allZero (.bits .b0 .b0 .b0 .b0) = true  := by rfl

end Playground

-- ### Natural Numbers

-- We put this section in a namespace so that our own definition of numbers
-- does not interfere with the one from the standard library. In the remainder
-- of the book, we'll use the standard library's.

namespace NatPlayground

-- All the types we have defined so far -- both "enumerated types" such as
-- `Day`, `Bool`, and `Bit` and tuple types such as `Nibble` built from them
-- -- are finite. The natural numbers, on the other hand, are an infinite set,
-- so we'll need to use a slightly richer form of type declaration to
-- represent them.

-- There are many representations of numbers to choose from. You are certainly
-- familiar with decimal notation (base 10), using the digits 0 through 9, for
-- example, to form the number 123. You have likely also encountered
-- hexadecimal notation (base 16), in which the same number is represented as
-- 7B, or octal (base 8), where it is 173, or binary (base 2), where it is
-- 1111011. Using an enumerated type to represent digits, we could use any of
-- these as our representation of natural numbers.

-- There are circumstances in which each of these choices is useful. The
-- binary representation is valuable in computer hardware because the digits
-- can be represented with just two distinct voltage levels, resulting in
-- simple circuitry.

-- Here we choose an even simpler *unary* (base 1) representation, for the
-- sake of streamlining proofs. As a Lean datatype, it uses two constructors.
-- The `zero` constructor represents the number zero. The `succ` constructor
-- can be applied to the representation of the natural number `n`, yielding
-- the representation of `n+1`, where `succ` stands for "successor." The
-- number `n` is then represented by `n` applications of `succ` to `zero`.

-- Here is the complete datatype definition:

inductive Nat : Type where
  | zero
  | succ (n : Nat)

-- Naturally, Lean has its own definition of natural numbers, with some
-- slightly fancy features for reasoning and notation. As we are just
-- beginning to reason about natural numbers, we use our own definition here
-- and introduce the Lean one in a later chapter.

-- We'll define some shorthands for numbers, `open`ing the `Nat` namespace so
-- we don't need to use `.` notation everywhere.

namespace Nat

def one   : Nat := succ zero
def two   : Nat := succ one
def three : Nat := succ two
def four  : Nat := succ three

-- We can also write functions on `Nat`.

@[irreducible]
def Nat.pred (n : Nat) : Nat :=
  match n with
  | zero => zero
  | succ n' => n'

@[irreducible]
def minustwo (n : Nat) : Nat :=
  match n with
  | zero => zero
  | succ (zero) => zero
  | succ (succ n') => n'

#eval minustwo four

-- You may wonder what the `@[irreducible]` means in the definitions above, or
-- the `seal` and `unseal` that we use in the examples below. Hold onto this
-- question; we will explain shortly.

#check succ  -- Nat → Nat
#check Nat.pred  -- Nat → Nat
#check minustwo  -- Nat → Nat

-- These are all things that can be applied to a number to yield a number.
-- However, there is a fundamental difference between `Nat.succ` and the other
-- two: functions like `Nat.pred` and `Nat.minustwo` are defined by giving
-- *computation rules* -- e.g., the definition of `Nat.pred` says that
-- `Nat.pred (succ (succ zero))` can be simplified to `succ zero` -- while the
-- definition of `Nat.succ` has no such behavior attached. Although it is like
-- a function in the sense that it can be applied to an argument, it does not
-- *do* anything at all! It is just the way we write down numbers.

@[irreducible]
def even (n : Nat) : Bool :=
  match n with
  | zero => true
  | succ (zero) => false
  | succ (succ n') => even n'

unseal even
example : even one = false  := by rfl
example : even four = true := by rfl
seal even

-- We could define `odd` by a similar recursive declaration, but here is a
-- simpler way:

@[irreducible]
def odd (n : Nat) : Bool :=
  not (even n)

unseal odd even
example : odd one = true  := by rfl
example : odd four = false := by rfl
seal odd even

@[irreducible]
def add (n : Nat) (m : Nat) : Nat :=
  match m with
  | zero => n
  | succ m' => succ (add n m')

-- We can also define infix notation for our `add` functions. Don't worry too
-- much about how this is defined; we will return to it in more detail later.

scoped infixl:65 " + " => add

-- ## Proof by Rewriting

-- ### Proving properties about functions in Lean

-- Being recursive, `add` is our first example of a more sophisticated class
-- of functions. In this chapter and beyond, we will *prove* properties about
-- recursive functions like `add` over inductive datatypes like `Nat` using
-- *simplification rules* about their behavior.

-- Here is a simple rule about `add`:

-- - `n + zero = n`

-- In Lean, this rule looks like this:

unseal add in
theorem add_zero : ∀ n : Nat, n + zero = n := by
  intro n
  rfl

#check add_zero

-- We can then use the `add_zero` rule to carry out a simple proof about
-- natural numbers!

theorem add_zero_zero (n : Nat) : n + zero + zero = n := by
  rewrite [add_zero]
  rewrite [add_zero]
  rfl

-- Let's walk through this proof.

-- ### Proof state and tactics

-- The "proof commands" -- `rewrite`, `rfl`, etc. -- are called *tactics*. The
-- `add_zero` in brackets is an *argument* to the `rewrite` tactic.

-- Hovering with the cursor over each line of the proof, we can see the *proof
-- state* in the Lean InfoView panel.

-- The proof state is divided into the *context*, before the ⊢, and the
-- *goal*, after the ⊢. The context is what we know at each point, while the
-- goal is what we are trying to prove.

-- A tactic manipulates both the goal and the context to get the goal into a
-- shape that is closer to the one we want. A tactic can also *close* (solve)
-- the current goal which finishes its proof.

-- Let's walk through the example above with this terminology in mind.

theorem add_zero_zero_explained (n : Nat) : n + zero + zero = n := by
  /- Move your cursor (click) here to see the initial proof state in
     the InfoView. The context is `n : Nat`. The goal is `n + zero + zero = n`. -/
  rewrite [add_zero]
  /- Now click here to see the new proof state that results from the tactic.
     Notice how `n + zero + zero` changes to `n + zero` in the goal. -/
  rewrite [add_zero]
  /- Again the goal changes, from `n + zero` to `n`. Now the proof state
     is an equality with both sides equal, so it can be closed by the
     tactic `rfl`. -/
  rfl
  /- The proof is now done! The Lean InfoView tells us there are "No Goals". -/

/-! Here's a simple proof for you to try. -/

theorem add_zero_zero_zero (n : Nat) : n + zero + zero + zero = n := by
  all_goals
    rewrite [add_zero]
    rewrite [add_zero]
    rewrite [add_zero]
    rfl

-- ### The `rewrite` tactic

-- As we saw above, the tactic that tells Lean to rewrite (part of) a goal or
-- hypothesis based on a rule is called `rewrite`. Given the rule `add_zero`,
-- which states that `add n zero` is equal to `n` for any `n`, we can replace
-- any `add n zero` in our proof with `n` via `rewrite [add_zero]`.

-- The `rewrite` tactic takes its argument(s) in square brackets.

-- ### The `rfl` tactic

-- The `rfl` tactic closes a goal of the shape `a = a`, for any `a`. It checks
-- that both sides of the equality are *definitionally equal* -- that is, that
-- they reduce to the same thing. (So, in particular, a term is always
-- definitionally equal to itself.)

-- ### A New `add` Rule

-- Here is another fundamental rule about addition:

-- `n + (succ m) = succ (n + m)`.

-- This is the rule we need to push `succ` around.

-- Here it is in Lean:

unseal add in
theorem add_succ : ∀ n m : Nat, n + (succ m) = succ (n + m) := by
  intro n m
  rfl

-- And here it is in a proof:

theorem add_one (n : Nat) : n + (succ zero) = succ (n + zero) + zero := by
  rewrite [add_succ]
  rewrite [add_zero]  /- notice how this handles an addition on both sides -/
  rewrite [add_zero]
  rfl

-- Again, we recommend stepping through these proofs in VS Code -- that is,
-- moving past each tactic with your cursor to see how it changes the proof
-- state.

-- ### Irreducibility, Rewriting, and Proof Engineering

-- The definitions and proofs above use a few somewhat mysterious conventions:
-- we write `@[irreducible]` above some of our definitions, and we write
-- `unseal` before some of our proofs and `seal` after them. These are not
-- things you will usually see in real Lean developments; however, we use them
-- i this book to enforce a particular convention to help you build good Lean
-- habits.

-- Lean, like any other programming language, has conventions and best
-- practices for writing good software. You are probably familiar with object
-- oriented programming, for example, in which it is considered good practice
-- not to access the fields of an object directly, but instead to use getter
-- and setter methods. This helps to encapsulate the object's definition, so
-- that, if its fields or implementation change, the interface it exposes to
-- the outside world remains the same.

-- The same principle applies to definitions proofs in Lean. In idiomatic
-- Lean, it is considered poor style to "peek" through definitions by using
-- `rfl` to implicitly simplify expressions that aren't syntactically
-- identical. If you take a look at the proofs of `add_zero` and `add_succ`
-- above, you will notice this is exactly what we did when we used the `rfl`
-- tactic.

-- In this text, to enforce idiomatic style, we mark definitions with
-- `@[irreducible]` to prevent this peeking, also called **definitional
-- equality abuse** (**defeq abuse**, for short). The `unseal` we wrote before
-- the proof of `add_zero` temporarily allows this, but only in that proof. We
-- allow unsealing the definition for `add_zero` and `add_succ`, but then
-- expect that from this point on, these foundational theorems should provide
-- a characterization of the behavior of `add` that makes further unsealing
-- unnecessary. Instead, we can rewrite by these theorems anywhere we want to
-- describe how `add` evaluates. The motivation for this strict discipline is
-- both readability and performance; unfolding definitions can have negative
-- effects as libraries scale.

-- These two theorems also follow a particular pattern. Let's look again at
-- the definition of `add`:

namespace AddPlayground
/- repeating the definition here for ease of reference:
def add (n : Nat) (m : Nat) : Nat :=
  match m with
  | zero => n
  | succ m' => succ (add n m') -/

unseal add in
theorem add_zero : forall (n : Nat), n + zero = n := by
  intro n
  rfl

unseal add in
theorem add_succ : forall (n m : Nat), n + (succ m) = succ (n + m) := by
  intro n m
  rfl

end AddPlayground

-- Each of `add_zero` and `add_succ` correspond to one branch of the `match`
-- statement defining `add` and describe how the evaluation of `add` proceeds
-- in that case. The `add_zero` theorem describes how `add n zero` evaluates,
-- while `add_succ` describes (symbolically) how `n + succ m` evaluates.
-- Because these theorems describe how to simplify more complex expressions
-- involving `add`, we call them *simplification lemmas* for `add`.

-- These are instances of a general pattern: each definition operating over
-- enumerated types like `Nat`, `Bool`, `Day`, or `Color` needs a
-- simplification lemma for each branch of control flow through the function.

-- So, for example, we need two simplification lemmas for the definition of
-- `pred`:

unseal Nat.pred in
theorem pred_zero : Nat.pred zero = zero := by rfl

unseal Nat.pred in
theorem pred_succ n : Nat.pred (succ n) = n := by rfl

-- Similarly, for each of the three branches of the definition of `even`, we
-- need one simplification lemma:

unseal even
theorem even_zero : even zero = true := rfl
theorem even_one : even (succ zero) = false := rfl
theorem even_succ_succ n : even (succ (succ n)) = even n := rfl
seal even

-- In the remainder of this textbook, we will pair definitions with their
-- simplification lemmas. After proving these lemmas, instead of using `rfl`
-- to peek through the definitions, we will prefer rewriting by the lemmas,
-- using `@[irreducible]` to enforce this policy, and only `unseal`ing the
-- definition in the proofs of those lemmas themselves.

-- ### Working with Numerals

-- We know from our definitions above that `one` is just `succ zero`, `two` is
-- `succ one`, and so on. We can write rules for these equalities too:

theorem one_eq_succ_zero : one = succ zero := by rfl
theorem two_eq_succ_one : two = succ one := by rfl
theorem three_eq_succ_two : three = succ two := by rfl
theorem four_eq_succ_three : four = succ three := by rfl

-- We can rewrite with these rules to expand numerals into their definitions,
-- which allows us to use our `add` rules. Here's an example of how to start a
-- proof this way. Finish the proof using the `add` rules:

theorem one_plus_one_eq_two : (one + one : Nat) = two := by
  rewrite [one_eq_succ_zero]
  all_goals
    rewrite [add_succ]
    rewrite [add_zero]
    rfl

-- Try the same for `two + two = four`.

theorem two_plus_two_eq_four : two + two = four := by
  all_goals
    rewrite [four_eq_succ_three, three_eq_succ_two,
             two_eq_succ_one, one_eq_succ_zero]
    rewrite [add_succ, add_succ, add_zero]
    rfl

-- Now that we know how addition is defined, we can use it to define
-- multiplication:

@[irreducible]
def mul (n m : Nat) : Nat :=
  match m with
  | zero => zero
  | succ m' => (mul n m') + n

scoped infixl:70 " * " => mul

-- Multiplication, like any function we will prove properties about, also has
-- simplification rules.

unseal mul in
theorem mul_zero : ∀ n : Nat, n * zero = zero := by
  intro n
  rfl

unseal mul add in
theorem mul_succ : ∀ n m : Nat, n * (succ m) = (n * m) + n := by
  intro n m
  rfl

-- Prove this property. (We have given you the first line.) Notice how
-- `rewrite` can take any number of arguments. You can use this rewrite with
-- all of the numeral rules at once, for example.

-- After each rewrite, check the proof state by placing the cursor immediately
-- after a rule to see how the goal is changing. This happens naturally as you
-- write the proof, which makes it convenient to use `rewrite` blocks with
-- multiple rules.

theorem test_mult1 : (two * two : Nat) = four := by
  rewrite [two_eq_succ_one, one_eq_succ_zero]
  all_goals
    rewrite [mul_succ, mul_succ, mul_zero]
    rewrite [add_succ, add_succ, add_zero]
    rewrite [add_succ, add_succ, add_zero]
    rfl

-- We can pattern-match two values at the same time:

-- When we say that Lean comes with almost nothing built-in, we really mean
-- it: even testing equality is a user-defined operation!

-- Here is a function `beq` that tests natural numbers for equality, yielding
-- a boolean.

@[irreducible]
def beq (n m : Nat) : Bool :=
  match n with
  | zero => match m with
            | zero => true
            | succ _ => false
  | succ n' => match m with
               | zero => false
               | succ m' => beq n' m'

-- Similarly, the `leb` function tests whether its first argument is less than
-- or equal to its second argument, yielding a boolean.

@[irreducible]
def leb (n m : Nat) : Bool :=
  match n with
  | zero => true
  | succ n' =>
      match m with
      | zero => false
      | succ m' => leb n' m'

unseal leb
theorem zero_leb (n : Nat) : leb zero n = true := by rfl
theorem succ_leb_zero (n : Nat) : leb (succ n) zero = false := by rfl
theorem succ_leb_succ (n m : Nat) : leb (succ n) (succ m) = leb n m := by rfl

example : leb two two = true  := by rfl
example : leb two four = true  := by rfl
example : leb four two = false := by rfl
seal leb

-- We'll be using `beq` a lot, so let's give it an infix notation.

scoped infixl:30 " == " => beq

-- We can also now define the simplification lemmas for `beq` with this new
-- notation, one for each of the four cases of control flow through the
-- function.

unseal beq
theorem zero_zero_beq_true : (zero == zero) = true := by rfl
theorem zero_succ_beq_false (n : Nat) : (zero == (succ n)) = false := by rfl
theorem succ_zero_beq_false (n : Nat) : ((succ n) == zero) = false := by rfl
theorem succ_succ_beq (n m : Nat) : ((succ n) == (succ m)) = (n == m) := by rfl
seal beq

-- We now have two symbols that both look like equality: `=` and `==`. We'll
-- have much more to say about their differences and similarities later. For
-- now, the main thing to notice is that `x = y` is a logical *claim* -- a
-- "proposition" -- that we can try to prove, while `x == y` is a boolean
-- *expression* whose value (either `true` or `false`) we can compute.

-- ### Exercise (1 star): ltb ⭐

-- Define a less-than function in terms of `leb`.

@[irreducible, autogradedDef 1.0]
def ltb (n m : Nat) : Bool
  := (leb (succ n) m)

unseal ltb leb
theorem ltb_test1 : ltb two two = false := (by rfl)
theorem ltb_test2 : ltb two four = true  := (by rfl)
@[autogradedProof 1.0]
theorem ltb_test3 : ltb four two = false := (by rfl)
seal ltb leb

-- ## General Proofs about Natural Numbers

-- We now begin to make claims about *general* natural numbers.

-- We begin by making a universal claim about all numbers `n` and `m` that are
-- equal to each other (`n = m`). The arrow symbol is pronounced "implies."
-- Enter it with `\to` or `\->` or `\r`.

-- The `intro` tactic moves the universally quantified variables and the
-- hypothesis into the context, giving them names. The goal is now to prove
-- `add n n = add m m` under the assumption `h : n = m`.

-- The tactic that tells Lean to perform replacement is one we have seen
-- before: `rewrite`. It can take a hypothesis from the context as an
-- argument, just like it can take a previously proved theorem. In this case,
-- we want to rewrite with the hypothesis `h`, which says that `n` and `m` are
-- equal, so that we can replace `n` with `m` in the goal.

-- After the rewrite, the goal is `m + m = m + m`, which can be closed by
-- `rfl`.

theorem add_id_example : ∀ n m : Nat,
  n = m →
  n + n = m + m
:= by
  intro n m
  intro h
  rewrite [h]
  rfl

-- ### Exercise (1 star): add_id_exercise ⭐

-- Remove `sorry` and fill in the proof.

@[autogradedProof 1.0]
theorem add_id_exercise : ∀ n m o : Nat,
  n = m → m = o → n + m = m + o
:= by
  all_goals
    intro n m o h1 h2
    rewrite [h1, h2]
    rfl

-- The `sorry` keyword tells Lean that we want to skip trying to prove this
-- theorem and just accept it as a given. This is often useful for developing
-- longer proofs.

-- Be careful, though: every time you say `sorry` you are leaving a door open
-- for total nonsense to enter Lean's safe, formally checked world!

-- The `#check` command can also be used to examine the statements of
-- previously declared lemmas and theorems.

#check mul_zero  -- ∀ (n : Nat), n * 0 = 0
#check mul_succ  -- ∀ (n m : Nat), n * Nat.succ m = n + n * m

-- We can use the `rewrite` tactic with a previously proved theorem instead of
-- a hypothesis from the context.

theorem add_mul_zero : ∀ p q : Nat,
    (p * zero) + (q * zero) = zero := by
  intro p q
  rewrite [mul_zero, mul_zero, add_zero]
  rfl

-- ## Proof by Case Analysis

-- Of course, not everything can be proved by simple calculation and
-- rewriting: In general, the presence of unknown, hypothetical values
-- (arbitrary numbers, booleans, etc.) can block proof.

example : ∀ n : Nat,
    (succ n == zero) = false := by
  intro n
  /-
    We can't rewrite by any lemmas here because `n` is unknown!
  -/
  sorry

-- The tactic that tells Lean to consider separate cases is called `cases`.

theorem add_one_neb_zero : ∀ n : Nat,
    (succ n == zero) = false := by
  intro n
  cases n
  case zero =>
    rewrite [succ_zero_beq_false]
    rfl
  case succ n' =>
    rewrite [succ_zero_beq_false]
    rfl

-- The `cases` tactic generates *two* subgoals, which we must prove,
-- separately, in order to get Lean to accept the theorem.

-- The generated subgoals are tagged by the names of the constructors.
-- `case zero =>` and `case succ n' =>` select which subgoal to work on next
-- and introduce variable names.

-- The `cases` tactic can be used with any inductively defined datatype. For
-- example, we use it next to prove that boolean negation is involutive (that
-- is, that negation is its own inverse).

theorem notb_involutive : ∀ b : Bool, (!!b) = b := by
  intro b
  cases b
  case false =>
    rewrite [Bool.not_false, Bool.not_true]
    rfl
  case true =>
    rewrite [Bool.not_true, Bool.not_false]
    rfl

theorem andb_commutative : ∀ b c : Bool,
    (b && c) = (c && b) := by
  intro b c
  cases b
  case true =>
    cases c
    case true =>
      rewrite [Bool.and_self]
      rfl
    case false =>
      rewrite [Bool.and_false, Bool.and_true]
      rfl
  case false =>
    cases c
    case true =>
      rewrite [Bool.and_true, Bool.and_false]
      rfl
    case false =>
      rewrite [Bool.and_self]
      rfl

theorem andb3_exchange : ∀ b c d : Bool,
    ((b && c) && d) = ((b && d) && c) := by
  intro b c d
  cases b
  case false =>
    cases c
    case true =>
      cases d
      case false =>
        rewrite [Bool.and_true, Bool.and_self]
        rfl
      case true =>
        rewrite [Bool.and_true]
        rfl
    case false =>
      cases d
      case false =>
        rewrite [Bool.and_self]
        rfl
      case true =>
        rewrite [Bool.and_self, Bool.and_true]
        rfl
  case true =>
    cases c
    case true =>
      cases d
      case false =>
        rewrite [Bool.and_self, Bool.and_false, Bool.and_true]
        rfl
      case true =>
        rewrite [Bool.and_self]
        rfl
    case false =>
      cases d
      case false =>
        rewrite [Bool.and_false]
        rfl
      case true =>
        rewrite [Bool.and_false, Bool.and_true, Bool.and_self]
        rfl

-- As you can see, proofs by cases can become very verbose. We will introduce
-- some tactics for writing shorter proofs by case analysis in `Tactics.lean`.

-- ### New Tactics: `rewrite ... at` and `exact`

-- Some new tactics will be useful for the exercises ahead.

-- The `rewrite` tactic can be used to rewrite in a hypothesis instead of the
-- goal. For example, if `h : P` is in the context and we have a rule `P = Q`,
-- then `rewrite [P = Q] at h` changes the hypothesis to `h : Q`.

-- The `exact` tactic closes a goal by providing the exact proof of the goal.
-- For example, if `h : P` is in the context and the goal is `P`, then
-- `exact h` closes the goal. You can also transform `h` slightly, but we will
-- explain how when we get to an example where we need to.

-- ### Exercise (2 stars): orb_false_true ⭐⭐

-- Prove the following claim.

-- Tip: the rewrite rule to simplify `(b || false)` is called `Bool.or_false`.

@[autogradedProof 2.0]
theorem orb_false_true : ∀ b : Bool,
    (b || false) = true → b = true := by
  all_goals
    intro b h
    rewrite [Bool.or_false] at h
    exact h

-- ### Exercise (1 star): zero_nbeq_add_1 ⭐

@[autogradedProof 1.0]
theorem zero_neb_add_one : ∀ n : Nat,
  (zero == succ n) = false := by
  all_goals
    intro n; cases n
    case zero => rewrite [zero_succ_beq_false]; rfl
    case succ n' => rewrite [zero_succ_beq_false]; rfl

-- ### More on Notation (Optional)

-- Lean has a very flexible notation system. Operators like `+` and `*` are
-- defined with specified precedence and associativity. For example, `+` has
-- precedence 65 and is left-associative, while `*` has precedence 70 and is
-- also left-associative. This means that `1+2*3*4` is parsed as
-- `1+((2*3)*4)`.

-- You can define custom notation using the `notation`, `infixl`, `infixr`,
-- `prefix`, and `postfix` commands.

-- Lean handles notation scoping through namespaces and *type classes* rather
-- than notation scopes. The numeric literal `3` can be interpreted as `Nat`,
-- `Int`, `Float`, etc., depending on the expected type, thanks to Lean's
-- `OfNat` type class. We explain type classes in full in a later chapter.

-- ### Structural Recursion (Optional)

-- Here is a copy of the definition of addition:

def add' (n : Nat) (m : Nat) : Nat :=
  match n with
  | zero => m
  | succ n' => succ (add' n' m)

-- When Lean checks this definition, it verifies that the recursion
-- terminates. Specifically, it checks that one of the parameters is
-- *structurally decreasing*. This implies that all calls to `add'` will
-- eventually terminate.

-- This requirement is a fundamental feature of Lean's design: In particular,
-- it guarantees that every function that can be defined in Lean will
-- terminate on all inputs. However, because Lean's termination analysis is
-- not always able to figure things out automatically, it is sometimes
-- necessary to provide hints or write functions in slightly different ways.

-- ### Exercise (2 stars): decreasing ⭐⭐

-- To get a concrete sense of this, find a way to write a sensible recursive
-- definition (of a simple function on numbers, say) that does actually
-- terminate on all inputs, but that Lean will reject because it cannot
-- automatically prove termination.

-- def factorial_bad (n : Nat) : Nat :=
--   if n == 0 then 1
--   else n * factorial_bad (n - 1)
-- This fails because Lean can't see that `n - 1` is structurally smaller.

-- ### Binary Numerals

-- ### Exercise (3 stars): binary ⭐⭐⭐

-- We can generalize our unary representation of natural numbers to the more
-- efficient binary representation by treating a binary number as a sequence
-- of constructors `b0` and `b1` (representing 0s and 1s), terminated by a
-- `z`.

-- For example:

-- | decimal | binary | unary | |:-------:| ---------------------:|
-- ------------------------------------------------------------:| | 0 |
-- `              z  ` |
-- `                                              zero      ` | | 1 |
-- `           b1 z  ` |
-- `                                         succ zero      ` | | 2 |
-- `       b0 (b1 z) ` |
-- `                                   succ (succ zero)     ` | | 3 |
-- `       b1 (b1 z) ` |
-- `                             succ (succ (succ zero))    ` | | 4 |
-- `   b0 (b0 (b1 z))` |
-- `                       succ (succ (succ (succ zero)))   ` | | 5 |
-- `   b1 (b0 (b1 z))` |
-- `                 succ (succ (succ (succ (succ zero))))  ` | | 6 |
-- `   b0 (b1 (b1 z))` |
-- `           succ (succ (succ (succ (succ (succ zero))))) ` | | 7 |
-- `   b1 (b1 (b1 z))` |
-- `     succ (succ (succ (succ (succ (succ (succ zero))))))` | | 8 |
-- `b0 (b0 (b0 (b1 z)))` |
-- `succ (succ (succ (succ (succ (succ (succ (succ zero)))))))` |

-- Note that the low-order bit is on the left and the high-order bit is on the
-- right -- the opposite of the way binary numbers are usually written. This
-- choice makes them easier to manipulate.

-- (Comprehension check: What unary numeral does `b0 z` represent?)

inductive Bin : Type where
  | z
  | b0 (n : Bin)
  | b1 (n : Bin)

@[irreducible, autogradedDef 1.0]
def incr (m : Bin) : Bin
  := (match m with
  | .z => .b1 .z
  | .b0 m' => .b1 m'
  | .b1 m' => .b0 (incr m'))

@[irreducible, autogradedDef 1.0]
def binToNat (m : Bin) : Nat
  := (match m with
  | .z => zero
  | .b0 m' => binToNat m' * two
  | .b1 m' => binToNat m' * two + one)

unseal incr
@[autogradedProof 0.5]
theorem incr_test1 : incr (.b1 .z) = .b0 (.b1 .z) := (by rfl)
@[autogradedProof 0.5]
theorem incr_test2 : incr (.b0 (.b1 .z)) = .b1 (.b1 .z) := (by rfl)
@[autogradedProof 0.5]
theorem incr_test3 : incr (.b1 (.b1 .z)) = .b0 (.b0 (.b1 .z)) := (by rfl)

theorem incr_z : incr .z = .b1 .z := (by rfl)
theorem incr_b0 m : incr (.b0 m) = .b1 m := (by rfl)
theorem incr_b1 m : incr (.b1 m) = .b0 (incr m) := (by rfl)
seal incr

unseal binToNat
theorem binToNat_z : binToNat .z = zero := (by rfl)
theorem binToNat_b0 m : binToNat (.b0 m) = binToNat m * two := (by rfl)
theorem binToNat_b1 m : binToNat (.b1 m) = binToNat m * two + one := (by rfl)
seal binToNat

unseal Nat.mul Nat.add incr binToNat
@[autogradedProof 0.5]
theorem binToNat_test1 : binToNat (.b0 (.b1 .z)) = two := (by rfl)
@[autogradedProof 0.5]
theorem binToNat_test2 : binToNat (incr (.b1 .z)) = add one (binToNat (.b1 .z)) := (by rfl)
@[autogradedProof 0.5]
theorem binToNat_test3 : binToNat (incr (incr (.b1 .z))) = add two (binToNat (.b1 .z)) := (by rfl)
theorem binToNat_test4 : binToNat (.b0 (.b0 (.b1 .z))) = four := (by rfl)
seal Nat.mul Nat.add incr binToNat

end Nat

-- ## More Exercises

-- ### Warmups

-- ### Exercise (1 star): identity_fn_applied_twice ⭐

-- Use the tactics you have learned so far to prove the following theorem
-- about boolean functions.

@[autogradedProof 1.0]
theorem identity_fn_applied_twice : ∀ f : Bool → Bool,
    (∀ x : Bool, f x = x) →
    ∀ b : Bool, f (f b) = b := by
  all_goals
    intro f h b
    rewrite [h, h]
    rfl

-- ### Exercise (1 star): negation_fn_applied_twice ⭐

-- Now state and prove a theorem `negation_fn_applied_twice` similar to the
-- previous one but where the hypothesis says that the function `f` has the
-- property that `f x = !x`.

theorem negation_fn_applied_twice : ∀ f : Bool → Bool,
    (∀ x : Bool, f x = !x) →
    ∀ b : Bool, f (f b) = b := by
  intro f h b
  rewrite [h, h]
  cases b
  case true => rewrite [Bool.not_true, Bool.not_false]; rfl
  case false => rewrite [Bool.not_false, Bool.not_true]; rfl

-- ### Exercise (3 stars): andb_eq_orb ⭐⭐⭐

-- Prove the following theorem.

@[autogradedProof 3.0]
theorem andb_eq_orb : ∀ b c : Bool,
    (b && c) = (b || c) →
  b = c := by
  all_goals
    intro b c h
    cases c
    case true =>
      /-
        h : true && c = true || c, i.e., h : c = true
      -/
      rewrite [Bool.and_true, Bool.or_true] at h
      rewrite [h]
      rfl
    case false =>
      /-
        h : false && c = false || c, i.e., h : false = c
      -/
      rewrite [Bool.and_false, Bool.or_false] at h
      rewrite [h]
      rfl
